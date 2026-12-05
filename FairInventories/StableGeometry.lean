import FairInventories.StableRounding

namespace FairInventories
namespace StableEF

open scoped InnerProductSpace
open InnerProductGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal projection onto the reference halfspace, with its angular lower bound. -/
theorem exists_halfspace_projection (u e : E) (δ : ℝ) (hδ : 0 < δ)
    (ha : e ≠ 0 → δ ≤ angle u e) :
    ∃ w : E, inner ℝ e w ≤ 0 ∧ inner ℝ u w = ‖w‖ ^ 2 ∧
      Real.sin (min δ (Real.pi / 2)) * ‖u‖ ≤ ‖w‖ := by
  by_cases hp : inner ℝ u e ≤ 0
  · refine ⟨u, ?_, real_inner_self_eq_norm_sq _, ?_⟩
    · simpa only [real_inner_comm] using hp
    · exact mul_le_of_le_one_left (norm_nonneg _) (Real.sin_le_one _)
  · have hp' : 0 < inner ℝ u e := lt_of_not_ge hp
    have he : e ≠ 0 := by intro hn; simp [hn] at hp'
    have hu : u ≠ 0 := by intro hn; simp [hn] at hp'
    have heN : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr he
    have huN : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    let p := inner ℝ u e
    let c := p / ‖e‖ ^ 2
    let w := u - c • e
    have hew : inner ℝ e w = 0 := by
      simp only [w, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm e u]
      dsimp [c, p]
      field_simp
      rw [real_inner_comm]
      ring
    have huw : inner ℝ u w = ‖u‖ ^ 2 - p ^ 2 / ‖e‖ ^ 2 := by
      simp only [w, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      dsimp [c, p]
      ring
    have hww : ‖w‖ ^ 2 = ‖u‖ ^ 2 - p ^ 2 / ‖e‖ ^ 2 := by
      rw [show w = u - c • e from rfl, norm_sub_sq_real, real_inner_smul_right,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      dsimp [c, p]
      field_simp
      ring
    have hc : Real.cos (angle u e) * (‖u‖ * ‖e‖) = p := by
      rw [cos_angle]
      exact div_mul_cancel₀ _ (mul_ne_zero huN heN)
    have hnorm : ‖w‖ = ‖u‖ * Real.sin (angle u e) := by
      apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (sin_angle_nonneg _ _))).mp
      rw [hww]
      have ht := Real.sin_sq_add_cos_sq (angle u e)
      have he2 : ‖e‖ ^ 2 ≠ 0 := pow_ne_zero 2 heN
      rw [← hc]
      field_simp
      nlinarith [congrArg (fun t : ℝ => ‖u‖ ^ 2 * ‖e‖ ^ 2 * t) ht]
    have hang : angle u e ≤ Real.pi / 2 := by
      by_contra hn
      have hh : Real.pi / 2 ≤ angle u e := (lt_of_not_ge hn).le
      exact hp ((inner_nonpos_iff_pi_div_two_le_angle).mpr hh)
    have hmin : min δ (Real.pi / 2) ≤ angle u e := (min_le_left _ _).trans (ha he)
    have hsin : Real.sin (min δ (Real.pi / 2)) ≤ Real.sin (angle u e) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by have := lt_min hδ Real.pi_div_two_pos; linarith) hang hmin
    exact ⟨w, hew.le, huw.trans hww.symm, hnorm ▸ (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hsin (norm_nonneg u))⟩

variable {G : Type*} [Fintype G]

/-- A bounded real offer on the safe side of an anchor's hyperplane. -/
theorem exists_real_offer (a e : G → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (ha : e ≠ 0 → δ ≤ angle (WithLp.toLp 2 a) (WithLp.toLp 2 e))
    (s : ℕ) :
    ∃ x : G → ℝ,
      e ⬝ᵥ x ≤ 0 ∧ a ⬝ᵥ x = (s : ℝ) * ‖a‖ ∧
      ∀ z, |x z| ≤ s / Real.sin (min δ (Real.pi / 2)) := by
  let u : EuclideanSpace ℝ G := WithLp.toLp 2 a
  let v : EuclideanSpace ℝ G := WithLp.toLp 2 e
  let σ := Real.sin (min δ (Real.pi / 2))
  have hσ : 0 < σ := Real.sin_pos_of_pos_of_lt_pi
    (lt_min hδ Real.pi_div_two_pos)
    ((min_le_right δ (Real.pi / 2)).trans_lt (by linarith [Real.pi_pos]))
  by_cases hau : a = 0
  · subst a
    refine ⟨0, by simp, by simp, fun z => ?_⟩
    simpa using div_nonneg (Nat.cast_nonneg s) hσ.le
  have hu : u ≠ 0 := by simpa [u] using hau
  have hav : v ≠ 0 → δ ≤ angle u v := by
    intro hv
    apply ha
    intro he
    apply hv
    simp [v, he]
  obtain ⟨w, hew, huw, hlow⟩ := exists_halfspace_projection u v δ hδ hav
  have hwpos : 0 < ‖w‖ := (mul_pos hσ (norm_pos_iff.mpr hu)).trans_le hlow
  have hw : ‖w‖ ≠ 0 := hwpos.ne'
  have hmax : ‖a‖ ≤ ‖u‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun z =>
    PiLp.norm_apply_le u z
  let c := (s : ℝ) * ‖a‖ / ‖w‖ ^ 2
  let q : EuclideanSpace ℝ G := c • w
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hqnorm : ‖q‖ = (s : ℝ) * ‖a‖ / ‖w‖ := by
    simp only [q, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    dsimp [c]
    field_simp
  have hqn : ‖q‖ ≤ (s : ℝ) / σ := by
    rw [hqnorm, div_le_div_iff₀ hwpos hσ]
    calc
      (s : ℝ) * ‖a‖ * σ ≤ (s : ℝ) * ‖u‖ * σ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg _)) hσ.le
      _ ≤ (s : ℝ) * ‖w‖ := by nlinarith [hlow, Nat.cast_nonneg (α := ℝ) s]
  refine ⟨q.ofLp, ?_, ?_, fun z => ?_⟩
  · have hvq : inner ℝ v q ≤ 0 := by
      simpa only [q, real_inner_smul_right] using mul_nonpos_of_nonneg_of_nonpos hc hew
    simpa [EuclideanSpace.inner_eq_star_dotProduct, v, dotProduct_comm] using hvq
  · have huq : inner ℝ u q = (s : ℝ) * ‖a‖ := by
      rw [show q = c • w from rfl, real_inner_smul_right, huw]
      dsimp [c]
      exact div_mul_cancel₀ _ (pow_ne_zero _ hw)
    simpa [EuclideanSpace.inner_eq_star_dotProduct, u, dotProduct_comm] using huq
  · exact (PiLp.norm_apply_le q z).trans hqn

end StableEF
end FairInventories
