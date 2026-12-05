import FairInventories.MixedBudget

namespace FairInventories

noncomputable def mixedGeneralT (b : ℕ) : ℝ := (3 * (b : ℝ) + 1) / 2
noncomputable def mixedGeneralH (b : ℕ) (σ : ℝ) : ℕ :=
  ⌈Real.sqrt 2 * (mixedGeneralT b + 1) / σ⌉₊

theorem mixedGeneralT_ge (b : ℕ) (hb : 1 ≤ b) : (b : ℝ) + 1 ≤ mixedGeneralT b := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  dsimp [mixedGeneralT]
  linarith

theorem mixedGeneralH_separates (b : ℕ) (σ : ℝ) :
    Real.sqrt 2 * (mixedGeneralT b + 1) / σ ≤ mixedGeneralH b σ := Nat.le_ceil _

theorem mixedGeneralH_separates_base (b : ℕ) (σ : ℝ) (hb : 1 ≤ b) (hσ : 0 < σ) :
    Real.sqrt 2 * ((b : ℝ) + 2) / σ ≤ mixedGeneralH b σ := by
  calc
    _ ≤ Real.sqrt 2 * (mixedGeneralT b + 1) / σ := by
      apply (div_le_div_iff_of_pos_right hσ).2
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      linarith [mixedGeneralT_ge b hb]
    _ ≤ _ := mixedGeneralH_separates b σ

theorem mixedGeneralH_le (b : ℕ) (σ : ℝ) (hb : 1 ≤ b) (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    (mixedGeneralH b σ : ℝ) ≤ 6 * b / σ := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hsqrt : Real.sqrt 2 ≤ (3 : ℝ) / 2 := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hn := Real.sqrt_nonneg (2 : ℝ)
    nlinarith
  have hT : 0 ≤ mixedGeneralT b + 1 := by dsimp [mixedGeneralT]; positivity
  have hceil : (mixedGeneralH b σ : ℝ) < Real.sqrt 2 * (mixedGeneralT b + 1) / σ + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hmain : Real.sqrt 2 * (mixedGeneralT b + 1) + σ ≤ 6 * b := by
    have hm := mul_le_mul_of_nonneg_right hsqrt hT
    dsimp [mixedGeneralT] at hm ⊢
    nlinarith
  have hdiv : Real.sqrt 2 * (mixedGeneralT b + 1) / σ + 1 ≤ 6 * b / σ := by
    calc
      _ = (Real.sqrt 2 * (mixedGeneralT b + 1) + σ) / σ := by field_simp
      _ ≤ _ := (div_le_div_iff_of_pos_right hσ).2 hmain
  linarith

theorem mixed_general_cost_le_A {n q H : ℕ} {η σ : ℝ} (hq : 1 ≤ q)
    (hη : 0 < η) (hη1 : η ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hH : (H : ℝ) ≤ 6 * mixedB η / σ) :
    2 * (n + q ^ 2) * H + n * mixedB η + 2 * q * mixedB η + q ^ 2 + n ≤ mixedA n q η σ := by
  have hb : (1 : ℝ) ≤ mixedB η := by exact_mod_cast mixedB_one_le hη hη1
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  let N : ℝ := n + (q : ℝ) ^ 2
  let X : ℝ := N * mixedB η / σ
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hX0 : 0 ≤ X := by dsimp [X]; positivity
  have hX : N * mixedB η ≤ X := by
    apply (le_div_iff₀ hσ).2
    exact mul_le_of_le_one_right (by positivity) hσ1
  have hNb : N ≤ N * mixedB η := le_mul_of_one_le_right hN hb
  have hnN : (n : ℝ) ≤ N := by dsimp [N]; nlinarith [sq_nonneg (q : ℝ)]
  have hqN : (q : ℝ) ≤ N := by dsimp [N]; nlinarith
  have hq2N : (q : ℝ) ^ 2 ≤ N := by dsimp [N]; linarith
  have hnb : (n : ℝ) * mixedB η ≤ X :=
    (mul_le_mul_of_nonneg_right hnN (by positivity)).trans hX
  have hqb : (q : ℝ) * mixedB η ≤ X :=
    (mul_le_mul_of_nonneg_right hqN (by positivity)).trans hX
  have hq2 : (q : ℝ) ^ 2 ≤ X := hq2N.trans (hNb.trans hX)
  have hnX : (n : ℝ) ≤ X := hnN.trans (hNb.trans hX)
  have hsep : 2 * N * H ≤ 12 * X := by
    calc
      _ ≤ 2 * N * (6 * mixedB η / σ) := mul_le_mul_of_nonneg_left hH (by positivity)
      _ = _ := by dsimp [X]; ring
  have hcost : ((2 * (n + q ^ 2) * H + n * mixedB η + 2 * q * mixedB η + q ^ 2 + n : ℕ) : ℝ) ≤ 20 * X := by
    push_cast
    change 2 * N * H + n * mixedB η + 2 * q * mixedB η + (q : ℝ) ^ 2 + n ≤ 20 * X
    linarith
  have hA : 20 * X ≤ (mixedA n q η σ : ℝ) := by
    convert Nat.le_ceil (20 * N * mixedB η / σ) using 1 <;> dsimp [mixedA, X, N] <;> ring
  exact_mod_cast hcost.trans hA

theorem pool_face_le_ceil {V coin η : ℝ} {D : ℕ} (hV : 0 ≤ V) (hVD : V ≤ D)
    (hη : 0 < η) (hcoin : η ≤ coin) : ⌊V / coin⌋₊ ≤ ⌈(D : ℝ) / η⌉₊ := by
  have hc : 0 < coin := hη.trans_le hcoin
  have hfloor : (⌊V / coin⌋₊ : ℝ) ≤ V / coin := Nat.floor_le (div_nonneg hV hc.le)
  have hratio : V / coin ≤ D / η := by
    calc
      _ ≤ D / coin := (div_le_div_iff_of_pos_right hc).2 hVD
      _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg D) hη hcoin
  exact_mod_cast hfloor.trans (hratio.trans (Nat.le_ceil _))

end FairInventories
