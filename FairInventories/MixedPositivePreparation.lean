import FairInventories.MixedGeneralHelpers

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G] [Nonempty A]

theorem prepare_projected_positive_pool [DecidableEq A] [DecidableEq G] (v : A → G → ℝ) (J : Finset G)
    (c : G) (F : G → ℕ) (η σ : ℝ) (H D : ℕ)
    (hcJ : c ∈ J) (hη : 0 < η) (hη1 : η ≤ 1) (hσ : 0 < σ)
    (hv : ∀ a z, 0 ≤ v a z) (hv1 : ∀ a z, v a z ≤ 1)
    (hvη : ∀ a z, 0 < v a z → η ≤ v a z)
    (hcoin : ∀ a, 0 < v a c)
    (hsep : ∀ a i, projectedUnit (v a) J ≠ projectedUnit (v i) J →
      σ ^ 2 ≤ 1 - projectedUnit (v a) J ⬝ᵥ projectedUnit (v i) J)
    (hH : Real.sqrt 2 * ((mixedB η : ℝ) + 2) / σ ≤ H)
    (hF : (∑ z, F z) ≤ D) :
    ∃ (winner : A) (d : ℕ) (S : A → G → ℕ),
      d ≤ ⌈(D : ℝ) / η⌉₊ ∧
      (∀ a z, S a z ≤ 2 * H + mixedB η) ∧
      (∀ a z, 0 < S a z → z ∈ J ∧ 0 < projectedUnit (v a) J z) ∧
      let x := fun a => (if a = winner then F else Pi.single c d) + S a
      EFX v x ∧
      (∀ a i, projectedUnit (v a) J ≠ projectedUnit (v i) J →
        util (v a) (x i) ≤ util (v a) (x a)) ∧
      (∀ a i, projectedUnit (v a) J = projectedUnit (v i) J →
        ∀ z ∈ J, 0 < v a z → util (v a) (x i) - util (v a) (x a) ≤ v a z) ∧
      ∀ a i, util (v a) (x i) - util (v a) (x a) ≤ v a c := by
  classical
  let u : A → G → ℝ := fun a => projectedUnit (v a) J
  let w := normalizedProjectionRows v J
  have hs (a : A) : 0 < projectionScale (v a) J := projectionScale_pos _ _
  have hune (a : A) : u a ≠ 0 := by
    intro hz
    have hp : 0 < u a c := by change 0 < projectedUnit (v a) J c; rw [projectedUnit_agree hcJ]; exact mul_pos (hs a) (hcoin a)
    simp [hz] at hp
  obtain ⟨winner, d, S, hd, _, hS, hSp, _, hfair, hcross, hgap⟩ :=
    prepare_positive_pool w u J c F (mixedB η) H σ (mixedB_one_le hη hη1) hcJ
      (fun a z => mul_nonneg (hs a).le (hv a z))
      (fun a => projectedUnit_self (projectedSize_pos_of_unit_ne_zero (hune a)))
      (fun a => projectedUnit_nonneg (hv a) J)
      (fun a z hz => by change z ∉ J at hz; simp [u, projectedUnit, hz])
      (fun a z hz => (projectedUnit_agree hz).symm)
      (fun a => mul_pos (hs a) (hcoin a))
      (fun a z hz => projected_coin_payment hcJ hη (hv1 a) (hvη a) hz)
      hσ hsep hH
  let x := fun a => (if a = winner then F else Pi.single c d) + S a
  have hscale (a : A) (y : G → ℕ) :
      util (w a) y = projectionScale (v a) J * util (v a) y := util_row_scale _ _ _
  have hcross' (a i : A) (hai : u a ≠ u i) : util (v a) (x i) ≤ util (v a) (x a) := by
    have h := hcross a i hai
    rw [hscale, hscale] at h
    exact (mul_le_mul_iff_of_pos_left (hs a)).mp h
  have hgap' (a i : A) (hai : u a = u i) (z : G) (hz : z ∈ J) (hp : 0 < v a z) :
      util (v a) (x i) - util (v a) (x a) ≤ v a z := by
    have h := hgap a i hai z hz (mul_pos (hs a) hp)
    rw [hscale, hscale] at h
    change projectionScale (v a) J * util (v a) (x i) -
      projectionScale (v a) J * util (v a) (x a) ≤ projectionScale (v a) J * v a z at h
    rw [← mul_sub] at h
    exact (mul_le_mul_iff_of_pos_left (hs a)).mp h
  refine ⟨winner, d, S, ?_, hS, hSp, ?_, hcross', hgap', ?_⟩
  · have hratio : util (w winner) F / w winner c = util (v winner) F / v winner c := by
      rw [hscale]
      change projectionScale (v winner) J * util (v winner) F /
        (projectionScale (v winner) J * v winner c) = _
      exact mul_div_mul_left _ _ (hs winner).ne'
    rw [hd, hratio]
    apply pool_face_le_ceil
    · exact Finset.sum_nonneg fun z _ => mul_nonneg (hv winner z) (Nat.cast_nonneg _)
    · exact (util_le_count (hv1 winner)).trans (Nat.cast_le.mpr hF)
    · exact hη
    · exact hvη winner c (hcoin winner)
  · exact (efx_row_scale_iff v (fun a => projectionScale (v a) J) hs x).mp hfair
  · intro a i
    by_cases hai : u a = u i
    · exact hgap' a i hai c hcJ (hcoin a)
    · have he := hcross' a i hai
      linarith [hcoin a]

end FairInventories
