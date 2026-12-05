import FairInventories.Charity
import FairInventories.MixedAdditions

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G]

omit [Fintype A] in
theorem util_single [DecidableEq G] (v : G → ℝ) (h : G) (b : ℕ) :
    util v (Pi.single h b) = v h * b := by
  simp [util, Pi.single_apply]

omit [Fintype A] in
/-- An improving package can retain a cheapest payment good while every deletion
remains below every old utility in its receiving projected class. -/
theorem exists_cheapest_improving_bundle
    (v : A → G → ℝ) (C : Set A) (U : A → ℝ) (S r : G → ℕ) (h : G) (b : ℕ)
    (hv : ∀ a z, 0 ≤ v a z) (hS : S h = 0) (hr : ∀ z, z ≠ h → r z = 0) (hrh : r h = b)
    (hsafe : ∀ a ∈ C, util (v a) S ≤ U a)
    (hi : ∃ a ∈ C, U a < util (v a) (S + r)) :
    ∃ a ∈ C, ∃ T : G → ℕ,
      T ≤ S + r ∧ U a < util (v a) T ∧
      0 < T h ∧ T h ≤ b ∧
      ∀ i ∈ C, ∀ z, 0 < T z → util (v i) T - v i z ≤ U i := by
  classical
  let want (T : G → ℕ) := ∃ a ∈ C, U a < util (v a) T
  have hstart : want (S + r) := by
    obtain ⟨a, haC, ha⟩ := hi
    exact ⟨a, haC, ha⟩
  obtain ⟨T, hT, hmin⟩ :=
    exists_minimal_le_of_wellFoundedLT want (S + r) hstart
  obtain ⟨a, haC, ha⟩ := hmin.1
  have hh : 0 < T h := by
    by_contra! hz
    have hTZ : T h = 0 := by omega
    have hle : T ≤ S := by
      intro z
      by_cases hzh : z = h
      · rw [hzh, hTZ]
        exact Nat.zero_le _
      · simpa [hr z hzh] using hT z
    exact (ha.trans_le ((util_mono (hv a) hle).trans (hsafe a haC))).false
  refine ⟨a, haC, T, hT, ha, hh, ?_, ?_⟩
  · simpa [hS, hrh] using hT h
  · intro i hiC z hz
    rw [← util_drop hz]
    by_contra! hbad
    have hd : Function.update T z (T z - 1) ≤ T := by
      intro j
      by_cases hj : j = z <;> simp [hj]
    have := hmin.2 (show want _ from ⟨i, hiC, hbad⟩) hd z
    simp only [Function.update_self] at this
    omega

omit [Fintype A] in
theorem cheapest_replacement_improves [DecidableEq G]
    {v : G → ℝ} {S : G → ℕ} {g h : G} {b : ℕ} {U : ℝ}
    (hg : 0 < S g) (hi : U < util v S) (hpay : v g ≤ v h * b) :
    U < util v (Function.update S g (S g - 1) + Pi.single h b) := by
  rw [util_add, util_drop hg, util_single]
  linarith

omit [Fintype A] in
theorem bounded_gap_of_cheapest_replacement [DecidableEq G]
    {v : G → ℝ} {S T : G → ℕ} {h : G} {b : ℕ} {U : ℝ}
    (hv : ∀ z, 0 ≤ v z) (hsafe : util v S ≤ U) (hprice : v h ≤ 1)
    (hT : T ≤ S + Pi.single h b) : util v T - U ≤ b := by
  have hm := util_mono hv hT
  rw [util_add, util_single] at hm
  have hp := mul_le_mul_of_nonneg_right hprice (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
  nlinarith

omit [Fintype A] in
theorem replace_preserves_class_efx [DecidableEq A]
    {v : A → G → ℝ} {x : A → G → ℕ} {C : Set A} {a : A} {T : G → ℕ}
    (he : EFXWithin v x C) (hi : util (v a) (x a) ≤ util (v a) T)
    (hT : ∀ i ∈ C, ∀ z, 0 < T z → util (v i) T - v i z ≤ util (v i) (x i)) :
    EFXWithin v (Function.update x a T) C := by
  intro i hiC j hjC z hz
  have better : util (v i) (x i) ≤ util (v i) (Function.update x a T i) := by
    by_cases hia : i = a
    · subst i; simpa using hi
    · simp [hia]
  apply le_trans _ better
  by_cases hja : j = a
  · subst j
    simpa using hT i hiC z (by simpa using hz)
  · simpa [hja] using he i hiC j hjC z (by simpa [hja] using hz)

end FairInventories
