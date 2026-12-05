import FairInventories.MixedNormalization
import FairInventories.MixedRationalBudget

namespace FairInventories.Effective

variable {A G K : Type*} [Fintype A] [Fintype G] [DecidableEq G]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

def rawDot (v w : G → K) (J : Finset G) : K := ∑ z ∈ J, v z * w z

def gram (v w : G → K) (J : Finset G) : K :=
  rawDot v v J * rawDot w w J - rawDot v w J ^ 2

def entryDen (v : A → G → K) : ℕ := 1 + ∑ i, ∑ z, ⌈(v i z)⁻¹⌉₊

def separationDen (v : A → G → K) : ℕ :=
  1 + ∑ J : Finset G, ∑ i, ∑ j, ⌈2 * rawDot (v i) (v i) J * rawDot (v j) (v j) J / gram (v i) (v j) J⌉₊

def entryLower (v : A → G → K) : ℚ := (entryDen v : ℚ)⁻¹
def separationLower (v : A → G → K) : ℚ := (separationDen v : ℚ)⁻¹

theorem entryDen_pos (v : A → G → K) : 0 < entryDen v := by unfold entryDen; omega
theorem separationDen_pos (v : A → G → K) : 0 < separationDen v := by unfold separationDen; omega

theorem entryLower_bounds (v : A → G → K) : 0 < entryLower v ∧ entryLower v ≤ 1 := by
  have hh : (1 : ℚ) ≤ entryDen v := by exact_mod_cast entryDen_pos v
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le hh),inv_le_one_of_one_le₀ hh⟩

theorem separationLower_bounds (v : A → G → K) : 0 < separationLower v ∧ separationLower v ≤ 1 := by
  have hh : (1 : ℚ) ≤ separationDen v := by exact_mod_cast separationDen_pos v
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le hh),inv_le_one_of_one_le₀ hh⟩

theorem entryLower_spec (e : K →+* ℝ) (he : StrictMono e) (v : A → G → K)
    (i : A) (z : G) (hz : 0 < e (v i z)) : (entryLower v : ℝ) ≤ e (v i z) := by
  have h₁ := Finset.single_le_sum (f := fun z => ⌈(v i z)⁻¹⌉₊) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)
  have h₂ := Finset.single_le_sum (f := fun i => ∑ z, ⌈(v i z)⁻¹⌉₊) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hle : ⌈(v i z)⁻¹⌉₊ ≤ entryDen v := by dsimp only [entryDen]; omega
  have hK : (v i z)⁻¹ ≤ (entryDen v : K) := (Nat.le_ceil _).trans (by exact_mod_cast hle)
  have hr : (e (v i z))⁻¹ ≤ (entryDen v : ℝ) := by simpa using he.monotone hK
  have hd : 0 < (entryDen v : ℝ) := by exact_mod_cast entryDen_pos v
  simpa [entryLower] using (inv_le_comm₀ hd hz).mpr hr

private theorem unit_dot (v w : G → ℝ) (J : Finset G) :
    projectedUnit v J ⬝ᵥ projectedUnit w J =
      rawDot v w J / (projectedSize v J * projectedSize w J) := by
  classical
  simp only [dotProduct,projectedUnit,rawDot]
  simp_rw [ite_mul_ite,div_mul_div_comm,zero_mul]
  rw [Finset.sum_ite_mem,Finset.sum_div]; simp

private theorem size_pos_of_unit {v : G → ℝ} {J : Finset G} (h : projectedUnit v J ≠ 0) :
    0 < projectedSize v J := by
  apply lt_of_le_of_ne (Real.sqrt_nonneg _)
  rintro hh
  change 0 = projectedSize v J at hh
  apply h; funext z
  simp [projectedUnit,← hh]

private theorem dot_lt_one (v w : G → ℝ) (hu : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (h : v ≠ w) : v ⬝ᵥ w < 1 := by
  have hn : (v-w) ⬝ᵥ (v-w) ≠ 0 := mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr h)
  have hpos := lt_of_le_of_ne (show 0 ≤ (v-w) ⬝ᵥ (v-w) from Finset.sum_nonneg fun _ _ => mul_self_nonneg _) hn.symm
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,hu,hw,dotProduct_comm w] at hpos
  linarith

theorem separationLower_spec (e : K →+* ℝ) (he : StrictMono e) (v : A → G → K)
    (hv : ∀ i z, 0 ≤ v i z) (J : Finset G) (i j : A)
    (hi : projectedUnit (fun z => e (v i z)) J ≠ 0) (hj : projectedUnit (fun z => e (v j z)) J ≠ 0)
    (hne : projectedUnit (fun z => e (v i z)) J ≠ projectedUnit (fun z => e (v j z)) J) :
    (separationLower v : ℝ)^2 ≤ 1 - projectedUnit (fun z => e (v i z)) J ⬝ᵥ projectedUnit (fun z => e (v j z)) J := by
  let a := fun z => e (v i z)
  let b := fun z => e (v j z)
  let u := projectedUnit a J
  let w := projectedUnit b J
  let B := projectedSize a J * projectedSize b J
  have hb : 0 < B := mul_pos (size_pos_of_unit hi) (size_pos_of_unit hj)
  have hcos : u ⬝ᵥ w < 1 := dot_lt_one _ _ (projectedUnit_self (size_pos_of_unit hi))
    (projectedUnit_self (size_pos_of_unit hj)) hne
  have hn : 0 ≤ u ⬝ᵥ w := Finset.sum_nonneg fun z _ => mul_nonneg
    (projectedUnit_nonneg (fun z => by simpa [a] using he.monotone (hv i z)) J z)
    (projectedUnit_nonneg (fun z => by simpa [b] using he.monotone (hv j z)) J z)
  have dotE (i j : A) : e (rawDot (v i) (v j) J) = rawDot (fun z => e (v i z)) (fun z => e (v j z)) J := by
    simp [rawDot]
  have sqE (a : G → ℝ) : rawDot a a J = projectedSize a J ^ 2 := by
    rw [projectedSize,Real.sq_sqrt (projectedSquare_nonneg _ _)]; simp [projectedSquare,rawDot,pow_two]
  have hAB : e (rawDot (v i) (v i) J * rawDot (v j) (v j) J) = B^2 := by
    rw [map_mul,dotE,dotE,sqE,sqE,mul_pow]
  have hC : e (rawDot (v i) (v j) J) = (u ⬝ᵥ w)*B := by
    rw [dotE]; exact ((eq_div_iff hb.ne').mp (unit_dot a b J)).symm
  have hD : e (gram (v i) (v j) J) = B^2 * (1-(u ⬝ᵥ w)^2) := by
    simp only [gram,map_sub,hAB,map_pow,hC]; ring
  let D := gram (v i) (v j) J
  have hDpos : 0 < e D := by rw [hD]; exact mul_pos (sq_pos_of_pos hb) (by nlinarith)
  let Z (J : Finset G) (i j : A) := ⌈2 * rawDot (v i) (v i) J * rawDot (v j) (v j) J / gram (v i) (v j) J⌉₊
  have h₁ := Finset.single_le_sum (f := Z J i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h₂ := Finset.single_le_sum (f := fun a => ∑ b, Z J a b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h₃ := Finset.single_le_sum (f := fun j => ∑ i, ∑ b, Z j i b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ J)
  have hsup : Z J i j ≤ separationDen v := by
    change _ ≤ 1 + ∑ j, ∑ i, ∑ b, Z j i b; omega
  let N := separationDen v
  have hNK : (2 * rawDot (v i) (v i) J * rawDot (v j) (v j) J / D) ≤ (N : K) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hsup)
  have hNr : 2*B^2 / e D ≤ (N : ℝ) := by
    have hh := he.monotone hNK
    rw [mul_assoc, map_div₀,map_mul,map_ofNat,hAB,map_natCast] at hh
    exact hh
  have hmul := (div_le_iff₀ hDpos).mp hNr
  have hh : 2 ≤ (N : ℝ) * (1 - (u ⬝ᵥ w)^2) := by
    apply le_of_mul_le_mul_right (a := B^2) _ (sq_pos_of_pos hb)
    rw [hD] at hmul
    linarith only [hmul]
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast separationDen_pos v
  have hNN : (0 : ℝ) < N := zero_lt_one.trans_le N1
  have hL : 1 ≤ (N : ℝ) * (1 - u ⬝ᵥ w) := by
    nlinarith [mul_nonneg hNN.le (sq_nonneg (1-u ⬝ᵥ w))]
  have hL' : (N : ℝ)⁻¹ ≤ 1-u ⬝ᵥ w := (inv_le_iff_one_le_mul₀ hNN).mpr (by simpa [mul_comm] using hL)
  have hNinv : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ N1
  change ((separationLower v : ℚ) : ℝ)^2 ≤ 1-u ⬝ᵥ w
  simp only [separationLower,Rat.cast_inv,Rat.cast_natCast]
  exact (show ((N : ℝ)⁻¹)^2 ≤ (N : ℝ)⁻¹ by nlinarith [inv_pos.mpr hNN]).trans hL'

end FairInventories.Effective
