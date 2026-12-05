import FairInventories.StableResidues

namespace FairInventories
namespace StableEF

open scoped BigOperators

variable {A G I : Type*} [Fintype A] [Fintype G] [Fintype I]

/-- The stable lattice gives a uniform complete-EF threshold. -/
theorem exists_stable_threshold {v : A → G → ℝ} (f : A → I) (w : I → G → ℝ)
    [Nonempty A] (hr : Represents v f w) (hf : Function.Surjective f)
    (δ : ℝ) (hδ : 0 < δ) (hsep : AngleSeparated w δ) :
    ∃ M : ℕ, ∀ k : G → ℕ, (∀ z, M ≤ k z) →
      (FeasibleEF v k ↔ (fun z => (k z : ℤ)) ∈ inventoryLattice f w) := by
  classical
  let g := groupGcd f
  have hg : 0 < g := groupGcd_pos f
  let R := G → Fin g
  let u : R → G → ℤ := fun r z => (r z).val
  have hrep : ∀ r : R, ∃ q : G → ℕ,
      ((u r ∈ inventoryLattice f w) →
        (FeasibleEF v q ∧ ∀ z, (g : ℤ) ∣ (q z : ℤ) - u r z)) := by
    intro r
    by_cases hmem : u r ∈ inventoryLattice f w
    · obtain ⟨q, hq, hqu⟩ := inventoryLattice_le_attainable hr hf hg hmem
      exact ⟨q, fun _ => ⟨hq, hqu⟩⟩
    · exact ⟨0, fun h => (hmem h).elim⟩
  choose q hq using hrep
  let B := ∑ r : R, ∑ z, q r z
  let M₀ : ℕ := ⌈4 * ((Fintype.card A : ℝ) ^ 2 / g) *
    (1 + 1 / Real.sin (min δ (Real.pi / 2)))⌉₊
  refine ⟨M₀ + B, fun k hk => ⟨feasible_mem_inventoryLattice hr, fun hkl => ?_⟩⟩
  let r : R := fun z => ⟨k z % g, Nat.mod_lt _ hg⟩
  have hkr : ∀ z, (g : ℤ) ∣ (k z : ℤ) - u r z := by
    intro z
    refine ⟨(k z / g : ℕ), ?_⟩
    change (k z : ℤ) - ((k z % g : ℕ) : ℤ) = (g : ℤ) * ((k z / g : ℕ) : ℤ)
    have heq : ((k z % g : ℕ) : ℤ) + (g : ℤ) * ((k z / g : ℕ) : ℤ) = k z := by
      exact_mod_cast Nat.mod_add_div (k z) g
    linarith
  have hrmem : u r ∈ inventoryLattice f w := by
    have hdiff : (fun z => (k z : ℤ)) - u r ∈ inventoryLattice f w :=
      AddSubgroup.mem_sup_left hkr
    convert (inventoryLattice f w).sub_mem hkl hdiff using 1
    ext z
    simp
  obtain ⟨hqr, hmod⟩ := hq r hrmem
  have hbound : ∀ z, q r z ≤ B := by
    intro z
    exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)).trans
      (Finset.single_le_sum (f := fun r : R => ∑ z, q r z)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
  have hleft : ∀ z, M₀ ≤ k z - q r z := by
    intro z
    have hb := hbound z
    have hkk := hk z
    omega
  have hqk : ∀ z, q r z ≤ k z := fun z => by have := hleft z; have := hk z; have := hbound z; omega
  have hdiv : ∀ z, g ∣ k z - q r z := by
    intro z
    have hz : (g : ℤ) ∣ (k z : ℤ) - q r z := by
      convert dvd_sub (hkr z) (hmod z) using 1 <;> ring
    apply Int.natCast_dvd_natCast.mp
    simpa only [Nat.cast_sub (hqk z)] using hz
  obtain ⟨x, hx, he, _⟩ := feasible_divisible f w hr δ hδ hsep (fun z => k z - q r z) hdiv (fun z => by
    calc
      _ ≤ (M₀ : ℝ) := Nat.le_ceil _
      _ ≤ (k z - q r z : ℕ) := by exact_mod_cast hleft z)
  have hfinal := feasible_add hqr (show FeasibleEF v (fun z => k z - q r z) from ⟨x, hx, he⟩)
  convert hfinal using 1
  ext z
  exact (Nat.add_sub_of_le (hqk z)).symm

/-- Stable complete EF at every inventory is equivalent to a full inventory lattice. -/
theorem sufficient_all_iff_lattice_top {v : A → G → ℝ} (f : A → I) (w : I → G → ℝ)
    [Nonempty A] (hr : Represents v f w) (hf : Function.Surjective f)
    (δ : ℝ) (hδ : 0 < δ) (hsep : AngleSeparated w δ) :
    Sufficient (FeasibleEF v) Set.univ ↔ inventoryLattice f w = ⊤ := by
  constructor
  · rintro ⟨M, hM⟩
    apply top_unique
    intro u _
    let k : G → ℕ := fun z => M + (u z).toNat
    let l : G → ℕ := fun z => M + (-u z).toNat
    have hk : FeasibleEF v k := hM k (fun z _ => Nat.le_add_right _ _)
    have hl : FeasibleEF v l := hM l (fun z _ => Nat.le_add_right _ _)
    have hku := feasible_mem_inventoryLattice hr hk
    have hlu := feasible_mem_inventoryLattice hr hl
    convert (inventoryLattice f w).sub_mem hku hlu using 1
    ext z
    simp only [Pi.sub_apply, k, l, Nat.cast_add, add_sub_add_left_eq_sub]
    exact (Int.toNat_sub_toNat_neg (u z)).symm
  · intro htop
    obtain ⟨M, hM⟩ := exists_stable_threshold f w hr hf δ hδ hsep
    exact ⟨M, fun k hk => (hM k (fun z => hk z (Set.mem_univ z))).mpr (by rw [htop]; trivial)⟩

end StableEF
end FairInventories
