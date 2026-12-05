import FairInventories.StableDivisible

namespace FairInventories
namespace StableEF

open scoped BigOperators

variable {A G I : Type*} [Fintype A] [Fintype G] [Fintype I]

theorem feasible_add {v : A → G → ℝ} {k l : G → ℕ}
    (hk : FeasibleEF v k) (hl : FeasibleEF v l) : FeasibleEF v (k + l) := by
  obtain ⟨x, hx, he⟩ := hk
  obtain ⟨y, hy, hf⟩ := hl
  refine ⟨fun a => x a + y a, ?_, ?_⟩
  · intro z
    simp [Pi.add_apply, Finset.sum_add_distrib, hx z, hy z]
  · intro a b
    simpa only [util_add] using add_le_add (he a b) (hf a b)

theorem feasible_mul {v : A → G → ℝ} {k : G → ℕ}
    (hk : FeasibleEF v k) (c : ℕ) : FeasibleEF v (fun z => c * k z) := by
  induction c with
  | zero =>
      convert feasibleEF_zero v using 1
      ext z
      simp
  | succ c ih =>
      convert feasible_add ih hk using 1
      ext z
      simp [Nat.succ_mul]

/-- Translating a signed EF allocation into nonnegative integer bundles. -/
theorem signed_allocation_to_nat (v : A → G → ℝ) (b : A → G → ℤ)
    (hb : SignedEF v b) :
    ∃ k : G → ℕ, FeasibleEF v k ∧
      ∀ z, (Fintype.card A : ℤ) ∣ (k z : ℤ) - ∑ a, b a z := by
  classical
  let t : G → ℤ := fun z => ∑ a, |b a z|
  have ht : ∀ a z, 0 ≤ b a z + t z := by
    intro a z
    have hl : |b a z| ≤ t z := Finset.single_le_sum (fun j _ => abs_nonneg (b j z)) (Finset.mem_univ a)
    linarith [neg_abs_le (b a z)]
  let x : A → G → ℕ := fun a z => (b a z + t z).toNat
  let k : G → ℕ := fun z => ∑ a, x a z
  have hx : ∀ a z, (x a z : ℤ) = b a z + t z := fun a z => Int.toNat_of_nonneg (ht a z)
  refine ⟨k, ⟨x, fun _ => rfl, ?_⟩, ?_⟩
  · intro a c
    rw [← intUtil_natCast, ← intUtil_natCast]
    simp only [hx]
    change intUtil (v a) (b c + t) ≤ intUtil (v a) (b a + t)
    simpa only [intUtil_add, add_le_add_iff_right] using hb a c
  · intro z
    refine ⟨t z, ?_⟩
    dsimp [k]
    simp only [Nat.cast_sum, hx, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring

/-- Residues represented by complete EF allocations form a subgroup modulo any positive modulus. -/
def attainableResidues (v : A → G → ℝ) (g : ℕ) (hg : 0 < g) : AddSubgroup (G → ℤ) where
  carrier := {u | ∃ k : G → ℕ, FeasibleEF v k ∧ ∀ z, (g : ℤ) ∣ (k z : ℤ) - u z}
  zero_mem' := ⟨0, feasibleEF_zero v, by simp⟩
  add_mem' := by
    rintro u u' ⟨k, hk, hku⟩ ⟨l, hl, hlu⟩
    refine ⟨k + l, feasible_add hk hl, fun z => ?_⟩
    convert dvd_add (hku z) (hlu z) using 1
    simp only [Pi.add_apply, Nat.cast_add]
    ring
  neg_mem' := by
    rintro u ⟨k, hk, hku⟩
    refine ⟨fun z => (g - 1) * k z, feasible_mul hk (g - 1), fun z => ?_⟩
    have hcast : ((g - 1 : ℕ) : ℤ) = g - 1 := by exact Nat.cast_sub (by omega)
    convert dvd_sub (dvd_mul_right (g : ℤ) (k z : ℤ)) (hku z) using 1
    simp only [Pi.neg_apply, Nat.cast_mul, hcast]
    ring

theorem multiples_le_attainable (v : A → G → ℝ) (g : ℕ) (hg : 0 < g) :
    multiples (G := G) g ≤ attainableResidues v g hg := by
  intro u hu
  exact ⟨0, feasibleEF_zero v, fun z => by simpa using dvd_neg.mpr (hu z)⟩

theorem groupGcd_dvd_card (f : A → I) : groupGcd f ∣ Fintype.card A := by
  rw [← sum_groupSize f]
  exact Finset.dvd_sum fun i _ => groupGcd_dvd f i

/-- Each neutral integer trade admits an EF inventory in its gcd residue. -/
theorem neutral_mem_attainable {v : A → G → ℝ} {f : A → I} {w : I → G → ℝ}
    (hr : Represents v f w) (hf : Function.Surjective f) (hg : 0 < groupGcd f)
    (i : I) {u : G → ℤ} (hu : u ∈ indifference (w i)) :
    u ∈ attainableResidues v (groupGcd f) hg := by
  classical
  obtain ⟨a₀, ha₀⟩ := hf i
  let q : I → G → ℤ := fun j => if j = i then 0 else if 0 ≤ intUtil (w j) u then u else 0
  let b : A → G → ℤ := fun a => q (f a) + if a = a₀ then u else 0
  have hq : q i = 0 := by simp [q]
  have hmenu : ∀ a, b a = u ∨ b a = 0 := by
    intro a
    by_cases ha : a = a₀
    · subst a
      simp [b, ha₀, hq]
    · simp only [b, ha, ite_false, add_zero]
      dsimp [q]
      split_ifs <;> simp
  have hown : ∀ a, intUtil (w (f a)) (b a) = max 0 (intUtil (w (f a)) u) := by
    intro a
    by_cases hai : f a = i
    · rw [hai]
      change intUtil (w i) u = 0 at hu
      have hb : b a = u ∨ b a = 0 := hmenu a
      rcases hb with hb | hb <;> simp [hb, hu]
    · have haa : a ≠ a₀ := by intro hh; apply hai; simpa [hh] using ha₀
      simp only [b, haa, ite_false, add_zero]
      dsimp [q]
      simp only [hai, ite_false]
      split_ifs with hp
      · rw [max_eq_right hp]
      · simp only [intUtil_zero]
        exact (max_eq_left (le_of_not_ge hp)).symm
  have hbEF : SignedEF v b := by
    intro a c
    obtain ⟨c₀, hc₀, hscale⟩ := intUtil_scaled hr a
    rw [hscale, hscale]
    apply mul_le_mul_of_nonneg_left _ hc₀.le
    rw [hown]
    rcases hmenu c with hc | hc
    · rw [hc]; exact le_max_right _ _
    · rw [hc, intUtil_zero]; exact le_max_left _ _
  obtain ⟨k, hk, hkt⟩ := signed_allocation_to_nat v b hbEF
  refine ⟨k, hk, fun z => ?_⟩
  have htotal : (∑ a, b a z) = (∑ j, (groupSize f j : ℤ) * q j z) + u z := by
    simp only [b, Pi.add_apply, Finset.sum_add_distrib]
    rw [grouped_sum_int f (fun j => q j z)]
    simp only [ite_apply, Pi.zero_apply]
    simp
  have hsum : (groupGcd f : ℤ) ∣ ∑ j, (groupSize f j : ℤ) * q j z := by
    apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_left (by exact_mod_cast groupGcd_dvd f j) _
  have hfirst := dvd_trans (show (groupGcd f : ℤ) ∣ Fintype.card A by exact_mod_cast groupGcd_dvd_card f) (hkt z)
  rw [htotal] at hfirst
  convert dvd_add hfirst hsum using 1 <;> ring

/-- Every stable lattice residue has a complete EF representative. -/
theorem inventoryLattice_le_attainable {v : A → G → ℝ} {f : A → I} {w : I → G → ℝ}
    (hr : Represents v f w) (hf : Function.Surjective f) (hg : 0 < groupGcd f) :
    inventoryLattice f w ≤ attainableResidues v (groupGcd f) hg := by
  apply sup_le
  · exact multiples_le_attainable v _ hg
  · apply iSup_le
    intro i
    intro u hu
    exact neutral_mem_attainable hr hf hg i hu

end StableEF
end FairInventories
