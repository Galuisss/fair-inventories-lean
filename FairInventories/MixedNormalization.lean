import FairInventories.MixedExchangeProcess
import FairInventories.MixedBudget

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G]

omit [Fintype A] in
theorem util_row_scale (v : G → ℝ) (s : ℝ) (x : G → ℕ) :
    util (fun z => s * v z) x = s * util v x := by
  simp only [util, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

omit [Fintype A] in
theorem efx_row_scale_iff (v : A → G → ℝ) (s : A → ℝ) (hs : ∀ a, 0 < s a)
    (x : A → G → ℕ) : EFX (fun a z => s a * v a z) x ↔ EFX v x := by
  constructor
  · intro he a b z hz
    have h := he a b z hz
    simp only [util_row_scale, ← mul_sub] at h
    exact (mul_le_mul_iff_of_pos_left (hs a)).mp h
  · intro he a b z hz
    simp only [util_row_scale, ← mul_sub]
    exact (mul_le_mul_iff_of_pos_left (hs a)).mpr (he a b z hz)

theorem feasibleEFX_row_scale_iff (v : A → G → ℝ) (s : A → ℝ) (hs : ∀ a, 0 < s a)
    (k : G → ℕ) : FeasibleEFX (fun a z => s a * v a z) k ↔ FeasibleEFX v k := by
  constructor <;> rintro ⟨x, hx, he⟩
  · exact ⟨x, hx, (efx_row_scale_iff v s hs x).mp he⟩
  · exact ⟨x, hx, (efx_row_scale_iff v s hs x).mpr he⟩

noncomputable def projectedSquare (v : G → ℝ) (J : Finset G) : ℝ := ∑ z ∈ J, v z ^ 2

noncomputable def projectedSize (v : G → ℝ) (J : Finset G) : ℝ :=
  Real.sqrt (projectedSquare v J)

noncomputable def projectedUnit (v : G → ℝ) (J : Finset G) : G → ℝ := by
  classical
  exact fun z => if z ∈ J then v z / projectedSize v J else 0

omit [Fintype A] in
theorem projectedSquare_nonneg (v : G → ℝ) (J : Finset G) : 0 ≤ projectedSquare v J :=
  Finset.sum_nonneg fun z _ => sq_nonneg (v z)

omit [Fintype A] in
theorem projectedSize_pos {v : G → ℝ} {J : Finset G} {c : G}
    (hc : c ∈ J) (hvc : v c ≠ 0) : 0 < projectedSize v J := by
  apply Real.sqrt_pos.mpr
  have hs : v c ^ 2 ≤ projectedSquare v J :=
    Finset.single_le_sum (fun z _ => sq_nonneg (v z)) hc
  exact (sq_pos_of_ne_zero hvc).trans_le hs

omit [Fintype A] in
theorem abs_le_projectedSize {v : G → ℝ} {J : Finset G} {c : G} (hc : c ∈ J) :
    |v c| ≤ projectedSize v J := by
  have hs : v c ^ 2 ≤ projectedSquare v J :=
    Finset.single_le_sum (fun z _ => sq_nonneg (v z)) hc
  have hn := Real.sqrt_nonneg (projectedSquare v J)
  have hsq := Real.sq_sqrt (projectedSquare_nonneg v J)
  rw [abs_le]
  constructor <;> dsimp [projectedSize] <;> nlinarith

omit [Fintype A] in
theorem projectedUnit_nonneg {v : G → ℝ} (hv : ∀ z, 0 ≤ v z) (J : Finset G) :
    ∀ z, 0 ≤ projectedUnit v J z := by
  classical
  intro z
  dsimp [projectedUnit]
  split_ifs
  · exact div_nonneg (hv z) (Real.sqrt_nonneg _)
  · rfl

omit [Fintype A] in
theorem projectedUnit_self {v : G → ℝ} {J : Finset G}
    (hpos : 0 < projectedSize v J) : projectedUnit v J ⬝ᵥ projectedUnit v J = 1 := by
  classical
  have hsqrt : projectedSize v J ^ 2 = projectedSquare v J :=
    Real.sq_sqrt (projectedSquare_nonneg v J)
  calc
    projectedUnit v J ⬝ᵥ projectedUnit v J =
        (∑ z ∈ J, v z ^ 2) / projectedSize v J ^ 2 := by
      simp only [dotProduct, projectedUnit]
      simp_rw [ite_mul_ite, ← pow_two, div_pow, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
      rw [Finset.sum_ite_mem, Finset.sum_div]
      simp
    _ = 1 := by
      change projectedSquare v J / projectedSize v J ^ 2 = 1
      rw [← hsqrt]
      exact div_self (pow_ne_zero 2 hpos.ne')

noncomputable def cheapestPositive (v : G → ℝ) : Option G := by
  classical
  exact if hp : (Finset.univ.filter fun z => 0 < v z).Nonempty then
    some (Classical.choose (Finset.exists_min_image _ v hp)) else none

omit [Fintype A] in
theorem cheapestPositive_spec {v : G → ℝ} {c : G} (hc : cheapestPositive v = some c) :
    0 < v c ∧ ∀ z, 0 < v z → v c ≤ v z := by
  classical
  dsimp only [cheapestPositive] at hc
  split_ifs at hc with hp
  · have he : Classical.choose (Finset.exists_min_image _ v hp) = c := Option.some.inj hc
    have hh := Classical.choose_spec (Finset.exists_min_image _ v hp)
    rw [he] at hh
    exact ⟨(Finset.mem_filter.mp hh.1).2,
      fun z hz => hh.2 z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)⟩
omit [Fintype A] in
theorem cheapestPositive_none_iff (v : G → ℝ) : cheapestPositive v = none ↔ ∀ z, v z ≤ 0 := by
  classical
  dsimp only [cheapestPositive]
  split_ifs with hp
  · constructor
    · intro hc; contradiction
    · intro hz
      obtain ⟨z, hzm⟩ := hp
      have hvz := (Finset.mem_filter.mp hzm).2
      exact (not_lt_of_ge (hz z) hvz).elim
  · simp only [true_iff]
    intro z
    by_contra! hz
    exact hp ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩

omit [Fintype A] in
theorem cheapestPositive_projected_mem {v : G → ℝ} {J : Finset G} {c : G}
    (hc : cheapestPositive (projectedUnit v J) = some c) : c ∈ J := by
  classical
  have hp := (cheapestPositive_spec hc).1
  by_contra hn
  simp [projectedUnit, hn] at hp

omit [Fintype A] in
theorem projectedSize_eq_zero_iff (v : G → ℝ) (J : Finset G) :
    projectedSize v J = 0 ↔ ∀ z ∈ J, v z = 0 := by
  constructor
  · intro h z hz
    have ha := abs_le_projectedSize (v := v) hz
    rw [h] at ha
    exact abs_nonpos_iff.mp ha
  · intro h
    have hs : projectedSquare v J = 0 := Finset.sum_eq_zero fun z hz => by simp [h z hz]
    simp [projectedSize, hs]

noncomputable def projectionScale (v : G → ℝ) (J : Finset G) : ℝ := by
  classical
  exact if 0 < projectedSize v J then (projectedSize v J)⁻¹ else 1

omit [Fintype A] in
theorem projectionScale_pos (v : G → ℝ) (J : Finset G) : 0 < projectionScale v J := by
  classical
  dsimp [projectionScale]
  split_ifs with h
  · exact inv_pos.mpr h
  · exact one_pos

omit [Fintype A] in
theorem projectedUnit_agree {v : G → ℝ} {J : Finset G} {z : G} (hz : z ∈ J) :
    projectedUnit v J z = projectionScale v J * v z := by
  classical
  dsimp [projectedUnit, projectionScale]
  rw [ite_eq_left hz]
  split_ifs with h
  · ring
  · have hzero : projectedSize v J = 0 :=
      le_antisymm (not_lt.mp h) (Real.sqrt_nonneg _)
    have hvzero := (projectedSize_eq_zero_iff v J).mp hzero z hz
    simp [hvzero]

omit [Fintype A] in
theorem projectedUnit_le_one (v : G → ℝ) (J : Finset G) (z : G) :
    projectedUnit v J z ≤ 1 := by
  classical
  by_cases hz : z ∈ J
  · by_cases hp : 0 < projectedSize v J
    · simp only [projectedUnit, ite_eq_left hz]
      exact (div_le_one hp).2 ((le_abs_self _).trans (abs_le_projectedSize hz))
    · have hzero : projectedSize v J = 0 := le_antisymm (not_lt.mp hp) (Real.sqrt_nonneg _)
      simp [projectedUnit, hz, hzero]
  · simp [projectedUnit, hz]

omit [Fintype A] in
theorem projectedSize_pos_of_unit_ne_zero {v : G → ℝ} {J : Finset G}
    (hu : projectedUnit v J ≠ 0) : 0 < projectedSize v J := by
  classical
  by_contra hn
  have hz : projectedSize v J = 0 := le_antisymm (not_lt.mp hn) (Real.sqrt_nonneg _)
  apply hu
  ext z
  simp [projectedUnit, hz]

omit [Fintype A] in
theorem projectedUnit_eq_zero_of_price_zero (v : G → ℝ) (J : Finset G) {z : G}
    (hz : v z = 0) : projectedUnit v J z = 0 := by
  classical
  simp [projectedUnit, hz]

noncomputable def normalizedProjectionRows (v : A → G → ℝ) (J : Finset G) : A → G → ℝ :=
  fun a z => projectionScale (v a) J * v a z

theorem exists_normalized_pool_closed (v : A → G → ℝ) (J : Finset G) (k : G → ℕ) (η : ℝ)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hv : ∀ a z, 0 ≤ v a z) (hv1 : ∀ a z, v a z ≤ 1)
    (hvη : ∀ a z, 0 < v a z → η ≤ v a z) :
    ∃ x,
      MixedExchange.Admissible (normalizedProjectionRows v J)
        (fun a => projectedUnit (v a) J)
        (fun a => cheapestPositive (projectedUnit (v a) J)) J k (mixedB η) x ∧
      ∀ a, util (normalizedProjectionRows v J a) (MixedExchange.outsidePool J k x) ≤
        util (normalizedProjectionRows v J a) (x a) := by
  classical
  let w := normalizedProjectionRows v J
  let b := mixedB η
  have hb : 1 ≤ b := mixedB_one_le hη hη1
  have hbη : 1 ≤ (b : ℝ) * η := by
    have hc : 1 / η ≤ (b : ℝ) := Nat.le_ceil _
    exact (div_le_iff₀ hη).mp hc
  have hs (a : A) : 0 < projectionScale (v a) J := projectionScale_pos _ _
  have hw (a : A) (z : G) : w a z = projectionScale (v a) J * v a z := rfl
  have hcheap (a : A) (c : G) (hc : cheapestPositive (projectedUnit (v a) J) = some c) :
      c ∈ J ∧ 0 < v a c ∧ 0 < projectedSize (v a) J := by
    have hcJ := cheapestPositive_projected_mem hc
    have hp := (cheapestPositive_spec hc).1
    rw [projectedUnit_agree hcJ] at hp
    have hvc : 0 < v a c := by nlinarith [hs a]
    exact ⟨hcJ, hvc, projectedSize_pos hcJ hvc.ne'⟩
  apply MixedExchange.exists_pool_closed w
    (fun a => projectedUnit (v a) J) (fun a => cheapestPositive (projectedUnit (v a) J))
    (J : Set G) k b hb
  · intro a z
    exact mul_nonneg (hs a).le (hv a z)
  · intro a i he
    exact congrArg cheapestPositive he
  · intro a c hc
    exact (hcheap a c hc).1
  · intro a z hz
    change z ∈ J at hz
    rw [hw, ← projectedUnit_agree hz]
    exact projectedUnit_le_one _ _ _
  · intro a ha z hz
    change z ∈ J at hz
    have hle := (cheapestPositive_none_iff _).mp ha z
    have hge := projectedUnit_nonneg (hv a) J z
    rw [hw, ← projectedUnit_agree hz]
    linarith
  · intro a c hc z _
    have hcη := hvη a c (hcheap a c hc).2.1
    have hm := mul_le_mul_of_nonneg_left hcη (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
    have hp : v a z ≤ v a c * b := by nlinarith [hv1 a z]
    have hscaled := mul_le_mul_of_nonneg_left hp (hs a).le
    simpa [hw, mul_assoc] using hscaled
  · intro a ha z _
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp ha
    have hcdata := hcheap a c hc
    have hnorm : η ≤ projectedSize (v a) J :=
      (hvη a c hcdata.2.1).trans ((le_abs_self _).trans (abs_le_projectedSize hcdata.1))
    have hscale : projectionScale (v a) J ≤ b := by
      simp only [projectionScale, ite_eq_left hcdata.2.2]
      rw [← one_div]
      apply (div_le_iff₀ hcdata.2.2).2
      have hm := mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
      nlinarith
    calc
      w a z = projectionScale (v a) J * v a z := hw a z
      _ ≤ projectionScale (v a) J * 1 := mul_le_mul_of_nonneg_left (hv1 a z) (hs a).le
      _ ≤ b := by simpa using hscale

end FairInventories
