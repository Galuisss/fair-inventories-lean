import FairInventories.MixedSeed

namespace FairInventories

variable {A G P : Type*} [Fintype A] [Fintype G] [Fintype P]

def auxiliaryMaximum (S : P → G → ℕ) (z : G) : ℕ := Finset.univ.sup fun i => S i z

theorem auxiliary_le_maximum (S : P → G → ℕ) (i : P) (z : G) : S i z ≤ auxiliaryMaximum S z := by
  change S i z ≤ Finset.univ.sup (fun a => S a z)
  exact Finset.le_sup (f := fun a : P => S a z) (Finset.mem_univ i)

theorem auxiliaryMaximum_le {S : P → G → ℕ} {B : ℕ} (hS : ∀ i z, S i z ≤ B) (z : G) :
    auxiliaryMaximum S z ≤ B := by
  exact Finset.sup_le fun i _ => hS i z

theorem auxiliaryMaximum_zero {S : P → G → ℕ} {J : Set G}
    (hS : ∀ i z, z ∉ J → S i z = 0) (z : G) (hz : z ∉ J) : auxiliaryMaximum S z = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact Finset.sup_le fun i _ => (hS i z hz).le

theorem cover_auxiliary_goods (v u : A → G → ℝ) (J : Set G) (S : P → G → ℕ)
    (hupos : ∀ a z, 0 ≤ u a z) (hagree : ∀ a z, z ∈ J → v a z = u a z)
    (hS : ∀ i z, z ∉ J → S i z = 0) :
    let r := positiveRounds u (auxiliaryMaximum S)
    EF v r ∧ (∀ a i, u a = u i → r a = r i) ∧
      (∀ a z, 0 < r a z → 0 < u a z) ∧
      (∀ a i, util (v a) (S i) ≤ util (v a) (r a)) ∧
      ∀ z, allocated r z ≤ Fintype.card A * auxiliaryMaximum S z := by
  classical
  intro r
  have hKzero (z : G) (hz : z ∉ J) : auxiliaryMaximum S z = 0 := auxiliaryMaximum_zero hS z hz
  have hrzero (a : A) (z : G) (hz : z ∉ J) : r a z = 0 := by
    simp [r, positiveRounds, hKzero z hz]
  have hrutil (a i : A) : util (v a) (r i) = util (u a) (r i) := by
    apply util_eq_on_positive_support
    intro z hz
    apply hagree a z
    by_contra hn
    rw [hrzero i z hn] at hz
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a i
    rw [hrutil, hrutil]
    exact positiveRounds_ef hupos _ a i
  · intro a i hai
    ext z
    simp [r, positiveRounds, hai]
  · intro a z hz
    by_contra hn
    simp [r, positiveRounds, hn] at hz
  · intro a i
    have hSutil : util (v a) (S i) = util (u a) (S i) := by
      apply util_eq_on_positive_support
      intro z hz
      apply hagree a z
      by_contra hn
      rw [hS i z hn] at hz
      omega
    rw [hSutil, hrutil]
    apply Finset.sum_le_sum
    intro z _
    by_cases hz : 0 < u a z
    · simp only [r, positiveRounds, ite_eq_left hz]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (auxiliary_le_maximum S i z)) hz.le
    · have hzero : u a z = 0 := le_antisymm (not_lt.mp hz) (hupos a z)
      simp [hzero]
  · intro z
    calc
      _ ≤ ∑ _a : A, auxiliaryMaximum S z := by
        apply Finset.sum_le_sum
        intro a _
        simp only [r, positiveRounds]
        split_ifs <;> omega
      _ = _ := by simp

theorem combined_auxiliary_cost {S : P → G → ℕ} {u : A → G → ℝ} {B : ℕ}
    (hS : ∀ i z, S i z ≤ B) (z : G) :
    (∑ i, S i z) + allocated (positiveRounds u (auxiliaryMaximum S)) z ≤
      (Fintype.card P + Fintype.card A) * B := by
  classical
  have hmax := auxiliaryMaximum_le hS z
  have hP : (∑ i, S i z) ≤ Fintype.card P * B := by
    calc
      _ ≤ ∑ _i : P, B := Finset.sum_le_sum fun i _ => hS i z
      _ = _ := by simp
  have hA : allocated (positiveRounds u (auxiliaryMaximum S)) z ≤ Fintype.card A * B := by
    calc
      _ ≤ ∑ _a : A, B := by
        apply Finset.sum_le_sum
        intro a _
        simp only [positiveRounds]
        split_ifs <;> omega
      _ = _ := by simp
  nlinarith

end FairInventories
