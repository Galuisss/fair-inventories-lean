import FairInventories.Basic

namespace FairInventories

noncomputable section

/-! The explicit integer budgets in Appendix D. The separation parameter below is
`σ = √γ`; keeping it separate makes the bookkeeping independent of geometry. -/

def mixedB (η : ℝ) : ℕ := ⌈1 / η⌉₊

def mixedH (b : ℕ) (σ : ℝ) : ℕ := ⌈Real.sqrt 2 * ((b : ℝ) + 2) / σ⌉₊

def mixedA (n q : ℕ) (η σ : ℝ) : ℕ :=
  ⌈20 * ((n : ℝ) + (q : ℝ) ^ 2) * mixedB η / σ⌉₊

def mixedU (n q t : ℕ) (η σ : ℝ) : ℕ :=
  (t - 1) * (mixedA n q η σ - 1)

def mixedL (n q t : ℕ) (η σ : ℝ) : ℕ := ⌈(mixedU n q t η σ : ℝ) / η⌉₊

def mixedD (n q t : ℕ) (η σ : ℝ) : ℕ :=
  (t - 1) * (mixedA n q η σ + q - 1) + q * mixedL n q t η σ + mixedB η

def mixedQ (n q t : ℕ) (η σ : ℝ) : ℕ := ⌈(mixedD n q t η σ : ℝ) / η⌉₊

def mixedM (n p q t : ℕ) (η σ : ℝ) : ℕ :=
  mixedA n q η σ + (2 * p - 1) * mixedQ n q t η σ + p * (p - 1)

def mixedBankCost (n q : ℕ) (η σ : ℝ) : ℕ :=
  2 * (n + q ^ 2) * mixedH (mixedB η) σ + n * mixedB η + q * mixedB η + n

def mixedZeroCost (n q : ℕ) (η σ : ℝ) : ℕ :=
  2 * (n + q ^ 2) * mixedH (mixedB η) σ +
    n * mixedB η + 2 * q * mixedB η + q ^ 2 + n

def mixedSingleA (n : ℕ) (η σ : ℝ) : ℕ :=
  ⌈64 * (n : ℝ) ^ 2 * mixedB η / σ⌉₊

def mixedSingleM (n t : ℕ) (η σ : ℝ) : ℕ :=
  ⌈((t - 1) * (mixedSingleA n η σ - 1) : ℕ) / η⌉₊

theorem mixedB_one_le {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) : 1 ≤ mixedB η := by
  have h : (1 : ℝ) ≤ (mixedB η : ℝ) := by
    calc
      (1 : ℝ) ≤ 1 / η := (le_div_iff₀ hη).2 (by simpa)
      _ ≤ (mixedB η : ℝ) := Nat.le_ceil _
  exact_mod_cast h

theorem mixedB_le {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    (mixedB η : ℝ) ≤ 2 / η := by
  have hceil : (mixedB η : ℝ) < 1 / η + 1 :=
    Nat.ceil_lt_add_one (le_of_lt (one_div_pos.mpr hη))
  have h1 : (1 : ℝ) ≤ 1 / η := (le_div_iff₀ hη).2 (by simpa)
  calc
    (mixedB η : ℝ) ≤ 1 / η + 1 := hceil.le
    _ ≤ 1 / η + 1 / η := add_le_add_right h1 _
    _ = 2 / η := by ring

theorem mixedH_le {b : ℕ} {σ : ℝ} (hb : 1 ≤ b) (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    (mixedH b σ : ℝ) ≤ 6 * b / σ := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hsqrt : Real.sqrt 2 ≤ (3 : ℝ) / 2 := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hn := Real.sqrt_nonneg (2 : ℝ)
    nlinarith
  have hc : (mixedH b σ : ℝ) < Real.sqrt 2 * ((b : ℝ) + 2) / σ + 1 := by
    exact Nat.ceil_lt_add_one (by positivity)
  have hmain : Real.sqrt 2 * ((b : ℝ) + 2) + σ ≤ 6 * b := by
    nlinarith
  have : Real.sqrt 2 * ((b : ℝ) + 2) / σ + 1 ≤ 6 * b / σ := by
    calc
      _ = (Real.sqrt 2 * ((b : ℝ) + 2) + σ) / σ := by field_simp
      _ ≤ _ := (div_le_div_iff_of_pos_right hσ).2 hmain
  linarith

theorem mixed_coin_payment_le (p Q d : ℕ) (hd : d ≤ Q) :
    (p - 1) * d + p * (Q + p - 1) ≤ (2 * p - 1) * Q + p * (p - 1) := by
  by_cases hp : p = 0
  · simp [hp]
  · have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp
    have hprod := Nat.mul_le_mul_left (p - 1) hd
    calc
      _ ≤ (p - 1) * Q + p * (Q + p - 1) := Nat.add_le_add_right hprod _
      _ = _ := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hp1
        have h2 : 2 * (1 + r) - 1 = 1 + 2 * r := by omega
        rw [h2]
        simp [Nat.add_sub_assoc]
        ring

theorem mixed_costs_le_A {n q : ℕ} {η σ : ℝ} (hq : 1 ≤ q)
    (hη : 0 < η) (hη1 : η ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    mixedBankCost n q η σ ≤ mixedA n q η σ ∧
      mixedZeroCost n q η σ ≤ mixedA n q η σ := by
  have hb : (1 : ℝ) ≤ mixedB η := by exact_mod_cast mixedB_one_le hη hη1
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hH := mixedH_le (mixedB_one_le hη hη1) hσ hσ1
  let N : ℝ := (n : ℝ) + (q : ℝ) ^ 2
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
  have hsep : 2 * N * mixedH (mixedB η) σ ≤ 12 * X := by
    calc
      _ ≤ 2 * N * (6 * mixedB η / σ) :=
        mul_le_mul_of_nonneg_left hH (by positivity)
      _ = _ := by dsimp [X]; ring
  have hcost : (mixedZeroCost n q η σ : ℝ) ≤ 20 * X := by
    simp only [mixedZeroCost, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    change 2 * N * mixedH (mixedB η) σ +
      n * mixedB η + 2 * q * mixedB η + (q : ℝ) ^ 2 + n ≤ 20 * X
    linarith
  have hA : 20 * X ≤ (mixedA n q η σ : ℝ) := by
    convert Nat.le_ceil (20 * N * mixedB η / σ) using 1 <;> dsimp [mixedA, X, N] <;> ring
  have hzero : mixedZeroCost n q η σ ≤ mixedA n q η σ := by
    exact_mod_cast hcost.trans hA
  refine ⟨?_, hzero⟩
  have hbank : mixedBankCost n q η σ ≤ mixedZeroCost n q η σ := by
    unfold mixedBankCost mixedZeroCost
    nlinarith
  exact hbank.trans hzero

theorem mixedA_bounds {n q : ℕ} {η σ : ℝ} (hq : 1 ≤ q)
    (hη : 0 < η) (hη1 : η ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    n ≤ mixedA n q η σ ∧ q ≤ mixedA n q η σ ∧ mixedB η ≤ mixedA n q η σ ∧
      (mixedA n q η σ : ℝ) ≤ 42 * ((n : ℝ) + (q : ℝ) ^ 2) / (η * σ) := by
  have hb : (1 : ℝ) ≤ mixedB η := by exact_mod_cast mixedB_one_le hη hη1
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  let N : ℝ := n + (q : ℝ) ^ 2
  let X : ℝ := N * mixedB η / σ
  have hN1 : 1 ≤ N := by dsimp [N]; nlinarith
  have hX : N * mixedB η ≤ X := by
    apply (le_div_iff₀ hσ).2
    exact mul_le_of_le_one_right (by positivity) hσ1
  have hX1 : 1 ≤ X := by nlinarith
  have hA : 20 * X ≤ (mixedA n q η σ : ℝ) := by
    convert Nat.le_ceil (20 * N * mixedB η / σ) using 1 <;> dsimp [mixedA, X, N] <;> ring
  have hnA : (n : ℝ) ≤ mixedA n q η σ := by dsimp [N] at hX; nlinarith
  have hqA : (q : ℝ) ≤ mixedA n q η σ := by dsimp [N] at hX; nlinarith
  have hbA : (mixedB η : ℝ) ≤ mixedA n q η σ := by nlinarith
  refine ⟨by exact_mod_cast hnA, by exact_mod_cast hqA, by exact_mod_cast hbA, ?_⟩
  have hceil : (mixedA n q η σ : ℝ) < 20 * X + 1 := by
    convert Nat.ceil_lt_add_one (show 0 ≤ 20 * N * mixedB η / σ by positivity) using 1 <;>
      dsimp [mixedA, X, N] <;> ring
  calc
    (mixedA n q η σ : ℝ) ≤ 21 * X := by linarith
    _ ≤ 21 * (N * (2 / η) / σ) := by
      dsimp [X]
      gcongr
      exact mixedB_le hη hη1
    _ = _ := by dsimp [N]; ring

theorem mixedSingleA_le {n : ℕ} {η σ : ℝ} (hn : 1 ≤ n)
    (hη : 0 < η) (hη1 : η ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    (mixedSingleA n η σ : ℝ) ≤ 130 * (n : ℝ) ^ 2 / (η * σ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : (1 : ℝ) ≤ mixedB η := by exact_mod_cast mixedB_one_le hη hη1
  let X : ℝ := (n : ℝ) ^ 2 * mixedB η / σ
  have hX1 : 1 ≤ X := by
    apply (le_div_iff₀ hσ).2
    nlinarith
  have hceil : (mixedSingleA n η σ : ℝ) < 64 * X + 1 := by
    convert Nat.ceil_lt_add_one
      (show 0 ≤ 64 * (n : ℝ) ^ 2 * mixedB η / σ by positivity) using 1 <;>
      dsimp [mixedSingleA, X] <;> ring
  calc
    (mixedSingleA n η σ : ℝ) ≤ 65 * X := by linarith
    _ ≤ 65 * ((n : ℝ) ^ 2 * (2 / η) / σ) := by
      dsimp [X]
      gcongr
      exact mixedB_le hη hη1
    _ = _ := by ring

theorem mixedSingle_cost_le {n q : ℕ} {η σ : ℝ} (hn : 1 ≤ n) (hq : q < n)
    (hη : 0 < η) (hη1 : η ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    2 * q ^ 2 * mixedH (mixedB η) σ + q * mixedB η + q * (n + mixedB η) ≤
      mixedSingleA n η σ - 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq' : (q : ℝ) ≤ n := by exact_mod_cast hq.le
  have hb : (1 : ℝ) ≤ mixedB η := by exact_mod_cast mixedB_one_le hη hη1
  let X : ℝ := (n : ℝ) ^ 2 * mixedB η / σ
  have hX1 : 1 ≤ X := by
    apply (le_div_iff₀ hσ).2
    nlinarith
  have hH := mixedH_le (mixedB_one_le hη hη1) hσ hσ1
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ mixedB η := Nat.cast_nonneg _
  have hq2 : (q : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
  have hbase : (n : ℝ) ^ 2 * mixedB η ≤ X := by
    apply (le_div_iff₀ hσ).2
    exact mul_le_of_le_one_right (by positivity) hσ1
  have hqb : (q : ℝ) * mixedB η ≤ X := by
    have : (q : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right this hb0).trans hbase
  have hqn : (q : ℝ) * n ≤ X := by
    have : (q : ℝ) * n ≤ (n : ℝ) ^ 2 := by nlinarith
    exact this.trans ((le_mul_of_one_le_right (sq_nonneg (n : ℝ)) hb).trans hbase)
  have hsep : 2 * (q : ℝ) ^ 2 * mixedH (mixedB η) σ ≤ 12 * X := by
    calc
      _ ≤ 2 * (q : ℝ) ^ 2 * (6 * mixedB η / σ) := by gcongr
      _ ≤ 2 * (n : ℝ) ^ 2 * (6 * mixedB η / σ) := by gcongr
      _ = _ := by dsimp [X]; ring
  have hcost :
      ((2 * q ^ 2 * mixedH (mixedB η) σ + q * mixedB η + q * (n + mixedB η) : ℕ) : ℝ) ≤
        15 * X := by
    push_cast
    nlinarith
  have hA : 64 * X ≤ (mixedSingleA n η σ : ℝ) := by
    convert Nat.le_ceil (64 * (n : ℝ) ^ 2 * mixedB η / σ) using 1 <;>
      dsimp [mixedSingleA, X] <;> ring
  have hstrict :
      ((2 * q ^ 2 * mixedH (mixedB η) σ + q * mixedB η + q * (n + mixedB η) : ℕ) : ℝ) + 1 ≤
        mixedSingleA n η σ := by linarith
  have hnat : 2 * q ^ 2 * mixedH (mixedB η) σ + q * mixedB η + q * (n + mixedB η) + 1 ≤
      mixedSingleA n η σ := by exact_mod_cast hstrict
  omega

theorem mixed_bank_bundle_le_D (n q t r : ℕ) (η σ : ℝ)
    (hq : 1 ≤ q) (hr : r ≤ t - 1) :
    mixedL n q t η σ + r * mixedA n q η σ ≤ mixedD n q t η σ := by
  have hA : mixedA n q η σ ≤ mixedA n q η σ + q - 1 := by omega
  have hL := Nat.mul_le_mul_right (mixedL n q t η σ) hq
  have hstock := Nat.mul_le_mul hr hA
  unfold mixedD
  nlinarith

theorem mixed_zero_bundle_le_D (n q t r : ℕ) (η σ : ℝ)
    (hq : 1 ≤ q) (hr : r ≤ t - 1) :
    ((t - 1) - r) * (mixedA n q η σ + q - 1) +
      q * (mixedL n q t η σ - 1) + r * mixedA n q η σ ≤ mixedD n q t η σ := by
  have hA : mixedA n q η σ ≤ mixedA n q η σ + q - 1 := by omega
  have hL := Nat.mul_le_mul_left q (Nat.sub_le (mixedL n q t η σ) 1)
  have hstock := Nat.mul_le_mul_left r hA
  have hpart : (t - 1 - r) + r = t - 1 := Nat.sub_add_cancel hr
  unfold mixedD
  nlinarith

theorem quota_reserve (k A q : ℕ) (hA : A ≤ k) :
    A + q * ((k - A) / q) ≤ k := by
  have h := Nat.mul_div_le (k - A) q
  omega

theorem stock_le_quota (k A q : ℕ) (hA : A ≤ k) (hq : 0 < q) :
    k ≤ A + q - 1 + q * ((k - A) / q) := by
  have hr := Nat.mod_lt (k - A) hq
  have hd := Nat.mod_add_div (k - A) q
  omega

end

end FairInventories
