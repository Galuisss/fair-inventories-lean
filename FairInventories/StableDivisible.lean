import FairInventories.StableCongruence

namespace FairInventories
namespace StableEF

open scoped BigOperators

variable {A G I : Type*} [Fintype A] [Fintype G] [Fintype I]

/-- Counting a partition into valuation groups. -/
theorem sum_groupSize (f : A → I) : ∑ i, groupSize f i = Fintype.card A := by
  classical
  simpa only [groupSize, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one] using Finset.sum_fiberwise Finset.univ f (fun _ => (1 : ℕ))

theorem groupGcd_pos (f : A → I) [Nonempty A] : 0 < groupGcd f := by
  classical
  apply Nat.pos_of_ne_zero
  rw [groupGcd, Finset.gcd_ne_zero_iff]
  let a : A := Classical.arbitrary A
  refine ⟨f a, Finset.mem_univ _, ?_⟩
  change (Finset.univ.filter fun b => f b = f a).card ≠ 0
  exact Finset.card_ne_zero.mpr ⟨a, by simp⟩

theorem grouped_sum_int (f : A → I) (q : I → ℤ) :
    (∑ a, q (f a)) = ∑ i, (groupSize f i : ℤ) * q i := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ f (fun a => q (f a))]
  apply Finset.sum_congr rfl
  intro i _
  trans ∑ _a ∈ Finset.univ.filter (fun a => f a = i), q i
  · apply Finset.sum_congr rfl
    intro a ha
    rw [(Finset.mem_filter.mp ha).2]
  · simp [groupSize]

theorem intUtil_scaled {v : A → G → ℝ} {f : A → I} {w : I → G → ℝ}
    (hr : Represents v f w) (a : A) :
    ∃ c : ℝ, 0 < c ∧ ∀ b : G → ℤ, intUtil (v a) b = c * intUtil (w (f a)) b := by
  obtain ⟨c, hc, he⟩ := hr a
  refine ⟨c, hc, fun b => ?_⟩
  simp only [intUtil, he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

/-- Explicit complete EF for every sufficiently large gcd-divisible inventory. -/
theorem feasible_divisible {v : A → G → ℝ} (f : A → I) (w : I → G → ℝ)
    [Nonempty A] (hr : Represents v f w) (δ : ℝ) (hδ : 0 < δ)
    (hsep : AngleSeparated w δ) (k : G → ℕ)
    (hkdiv : ∀ z, groupGcd f ∣ k z)
    (hk : ∀ z, 4 * ((Fintype.card A : ℝ) ^ 2 / groupGcd f) *
      (1 + 1 / Real.sin (min δ (Real.pi / 2))) ≤ k z) :
    ∃ x : A → G → ℕ, Complete x k ∧ EF v x ∧
      ∀ a b, f a = f b → x a = x b := by
  classical
  let g := groupGcd f
  let a : I → ℕ := fun i => groupSize f i / g
  let R := ∑ i, a i
  let n := Fintype.card A
  let C := 1 + 1 / Real.sin (min δ (Real.pi / 2))
  have hg : 0 < g := groupGcd_pos f
  have hn : 0 < n := Fintype.card_pos
  have hgi : ∀ i, g ∣ groupSize f i := groupGcd_dvd f
  have hga : ∀ i, g * a i = groupSize f i := fun i => Nat.mul_div_cancel' (hgi i)
  have hgn : g * R = n := by
    dsimp [R]
    rw [Finset.mul_sum]
    simpa only [hga] using sum_groupSize f
  have hR : 0 < R := by nlinarith
  have hgcda : Finset.univ.gcd a = 1 := by
    let a₀ : A := Classical.arbitrary A
    apply Finset.gcd_div_eq_one (f := groupSize f) (Finset.mem_univ (f a₀))
    change (Finset.univ.filter fun b => f b = f a₀).card ≠ 0
    exact Finset.card_ne_zero.mpr ⟨a₀, by simp⟩
  let K : G → ℤ := fun z => (k z / g : ℕ)
  have hgK : ∀ z, (g : ℤ) * K z = k z := by
    intro z
    dsimp [K]
    exact_mod_cast Nat.mul_div_cancel' (hkdiv z)
  obtain ⟨h, hEF, hmod, hB⟩ := exists_congruence_increments w δ hδ hsep a hgcda R hR dvd_rfl K
  let E : G → ℤ := fun z => (K z - ∑ i, (a i : ℤ) * h i z) / R
  let B : I → G → ℤ := fun i => h i + E
  have hRE : ∀ z, (R : ℤ) * E z = K z - ∑ i, (a i : ℤ) * h i z := by
    intro z
    exact Int.mul_ediv_cancel' (hmod z)
  have htotal : ∀ z, ∑ i, (groupSize f i : ℤ) * B i z = k z := by
    intro z
    have haR : ∑ i, (a i : ℤ) = R := by exact_mod_cast (rfl : ∑ i, a i = R)
    have hga' : ∀ i, (groupSize f i : ℤ) = (g : ℤ) * a i := by
      intro i
      exact_mod_cast (hga i).symm
    simp only [B, Pi.add_apply, hga', mul_add, Finset.sum_add_distrib]
    calc
      (∑ i, (g : ℤ) * a i * h i z) + ∑ i, (g : ℤ) * a i * E z =
        (g : ℤ) * ((∑ i, (a i : ℤ) * h i z) + (R : ℤ) * E z) := by
          have hs₁ : (∑ i, (g : ℤ) * a i * h i z) = (g : ℤ) * ∑ i, (a i : ℤ) * h i z := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
          rw [hs₁, ← Finset.sum_mul, ← Finset.mul_sum, haR]
          ring
      _ = k z := by rw [hRE]; convert hgK z using 1 <;> ring
  have hsin : 0 < Real.sin (min δ (Real.pi / 2)) := Real.sin_pos_of_pos_of_lt_pi
    (lt_min hδ Real.pi_div_two_pos)
    ((min_le_right δ (Real.pi / 2)).trans_lt (by linarith [Real.pi_pos]))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hnR : (n : ℝ) = (g : ℝ) * R := by exact_mod_cast hgn.symm
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hnRpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hbudget : ∀ z, 4 * (n : ℝ) * R * C ≤ k z := by
    intro z
    convert hk z using 1
    dsimp [n, C]
    change 4 * (n : ℝ) * R * C = 4 * ((n : ℝ) ^ 2 / g) * C
    rw [hnR]
    field_simp
  have hnonneg : ∀ i z, 0 ≤ B i z := by
    intro i z
    have hdiff : ∀ j, (B j z : ℝ) ≤ (B i z : ℝ) + 4 * ((R : ℝ) - 1) * C := by
      intro j
      have hi := abs_le.mp (hB i z)
      have hj := abs_le.mp (hB j z)
      dsimp [B]
      push_cast
      dsimp [C] at *
      linarith
    have hsum : (k z : ℝ) ≤ (n : ℝ) * ((B i z : ℝ) + 4 * ((R : ℝ) - 1) * C) := by
      have htot : (∑ j, (groupSize f j : ℝ) * (B j z : ℝ)) = k z := by
        exact_mod_cast htotal z
      have hcount : (∑ j, (groupSize f j : ℝ)) = n := by exact_mod_cast sum_groupSize f
      rw [← htot, ← hcount, Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hdiff j) (Nat.cast_nonneg _)
    have hBi : (0 : ℝ) ≤ B i z := by nlinarith [hbudget z]
    exact_mod_cast hBi
  let x : A → G → ℕ := fun a z => (B (f a) z).toNat
  have hx : ∀ a z, (x a z : ℤ) = B (f a) z := by
    intro a z
    exact Int.toNat_of_nonneg (hnonneg _ _)
  refine ⟨x, ?_, ?_, ?_⟩
  · intro z
    have heq : (∑ a, (x a z : ℤ)) = k z := by
      simp only [hx]
      rw [grouped_sum_int f (fun i => B i z)]
      exact htotal z
    exact_mod_cast heq
  · intro a b
    obtain ⟨c, hc, hs⟩ := intUtil_scaled hr a
    have ht : intUtil (w (f a)) (B (f b)) ≤ intUtil (w (f a)) (B (f a)) := by
      dsimp [B]
      simp only [intUtil_add, add_le_add_iff_right]
      exact hEF (f a) (f b)
    have hf := mul_le_mul_of_nonneg_left ht hc.le
    rw [← hs, ← hs] at hf
    change util (v a) (x b) ≤ util (v a) (x a)
    rw [← intUtil_natCast, ← intUtil_natCast]
    simpa only [hx] using hf
  · intro a b hab
    ext z
    simp [x, hab]

end StableEF
end FairInventories
