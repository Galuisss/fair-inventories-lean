import FairInventories.MixedResource
import FairInventories.MixedPositivePool
import FairInventories.MixedInitial
import FairInventories.MixedCover
import FairInventories.MixedRounds
import FairInventories.MixedGeneralBudget

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G]

theorem projected_coin_payment {v : G → ℝ} {J : Finset G} {c z : G} {η : ℝ}
    (hc : c ∈ J) (hη : 0 < η) (hv1 : ∀ z, v z ≤ 1)
    (hvη : ∀ z, 0 < v z → η ≤ v z)
    (hz : cheapestPositive (projectedUnit v J) = some z) :
    projectedUnit v J c ≤ projectedUnit v J z * mixedB η := by
  have hs := projectionScale_pos v J
  have hzdata := projected_cheapest_spec hz
  rw [projectedUnit_agree hc, projectedUnit_agree hzdata.1]
  have hηb : 1 ≤ η * (mixedB η : ℝ) := by
    have h := (div_le_iff₀ hη).mp (Nat.le_ceil (1 / η))
    simpa [mixedB, mul_comm] using h
  have hb := mul_le_mul_of_nonneg_right (hvη z hzdata.2.1)
    (Nat.cast_nonneg (mixedB η) : (0 : ℝ) ≤ mixedB η)
  calc
    _ ≤ projectionScale v J * 1 := mul_le_mul_of_nonneg_left (hv1 c) hs.le
    _ ≤ projectionScale v J * (v z * mixedB η) :=
      mul_le_mul_of_nonneg_left (hηb.trans hb) hs.le
    _ = _ := by ring

theorem efx_add_projected_rounds (v : A → G → ℝ) (J : Finset G)
    (x : A → G → ℕ) (r : G → ℕ)
    (hv : ∀ a z, 0 ≤ v a z)
    (he : EFX (normalizedProjectionRows v J) x)
    (hcross : ∀ a i, projectedUnit (v a) J ≠ projectedUnit (v i) J →
      util (normalizedProjectionRows v J a) (x i) ≤
      util (normalizedProjectionRows v J a) (x a))
    (hgap : ∀ a i, projectedUnit (v a) J = projectedUnit (v i) J →
      ∀ z, 0 < projectedUnit (v a) J z →
      util (normalizedProjectionRows v J a) (x i) -
      util (normalizedProjectionRows v J a) (x a) ≤ normalizedProjectionRows v J a z)
    (hr : ∀ z ∉ J, r z = 0) :
    EFX v (fun a => x a + positiveRounds v r a) := by
  classical
  let w := normalizedProjectionRows v J
  let u : A → G → ℝ := fun a => projectedUnit (v a) J
  let R := positiveRounds v r
  have hs (a : A) : 0 < projectionScale (v a) J := projectionScale_pos _ _
  have hR : EF w R := by
    intro a i
    change util (fun z => projectionScale (v a) J * v a z) (R i) ≤
      util (fun z => projectionScale (v a) J * v a z) (R a)
    rw [util_row_scale, util_row_scale]
    exact mul_le_mul_of_nonneg_left (positiveRounds_ef hv r a i) (hs a).le
  have hshare (a i : A) (hai : u a = u i) : R a = R i := by
    ext z
    by_cases hz : z ∈ J
    · have hza := projectedUnit_agree (v := v a) hz
      have hzi := projectedUnit_agree (v := v i) hz
      have hEq := congrFun hai z
      have hpos : 0 < v a z ↔ 0 < v i z := by
        calc
          0 < v a z ↔ 0 < u a z := by change 0 < v a z ↔ 0 < projectedUnit (v a) J z; rw [hza]; exact (mul_pos_iff_of_pos_left (hs a)).symm
          _ ↔ 0 < u i z := by rw [hEq]
          _ ↔ 0 < v i z := by change 0 < projectedUnit (v i) J z ↔ 0 < v i z; rw [hzi]; exact mul_pos_iff_of_pos_left (hs i)
      simp only [R, positiveRounds, hpos]
    · simp [R, positiveRounds, hr z hz]
  have hclass : MixedExchange.ClassEFX w u (fun a => x a + R a) := by
    apply MixedExchange.classEFX_add_of_new_prices (fun a i _ => he a i) hshare
    intro a i hai z hz
    have hvz : 0 < v a z := by
      by_contra hn
      simp [R, positiveRounds, hn] at hz
    have hzJ : z ∈ J := by
      by_contra hn
      simp [R, positiveRounds, hr z hn] at hz
    apply hgap a i hai z
    rw [projectedUnit_agree hzJ]
    exact mul_pos (hs a) hvz
  have hfair : EFX w (fun a => x a + R a) := by
    intro a i z hz
    by_cases hai : u a = u i
    · exact hclass a i hai z hz
    · have h := hcross a i hai
      have hr' := hR a i
      have hp : 0 ≤ w a z := mul_nonneg (hs a).le (hv a z)
      simp only [util_add]
      linarith
  exact (efx_row_scale_iff v (fun a => projectionScale (v a) J) hs _).mp hfair

end FairInventories


namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G]

theorem efx_add_common_coin [DecidableEq G] (v : A → G → ℝ)
    (x : A → G → ℕ) (c : G) (N : ℕ)
    (he : EFX v x)
    (hgap : ∀ a i, util (v a) (x i) - util (v a) (x a) ≤ v a c) :
    EFX v (fun a => x a + Pi.single c N) := by
  intro a i z hz
  simp only [util_add]
  by_cases hx : 0 < x i z
  · have h := he a i z hx
    linarith
  · have hn : 0 < (Pi.single c N : G → ℕ) z := by
      change 0 < x i z + (Pi.single c N : G → ℕ) z at hz
      omega
    have hzc : z = c := by
      by_contra hne
      simp [Pi.single_apply, hne] at hn
    subst z
    have h := hgap a i
    linarith

theorem count_single_with_ignored
    (x : A → G → ℕ) (E envelope : G → ℕ) (D : ℕ)
    (hbound : ∀ z, allocated x z + E z ≤ envelope z)
    (hcount : (∑ z, envelope z) ≤ D) (i : A) :
    (∑ z, (x i z + E z)) ≤ D := by
  apply le_trans _ hcount
  apply Finset.sum_le_sum
  intro z _
  exact (Nat.add_le_add_right (allocated_single_le x i z) (E z)).trans (hbound z)

end FairInventories
