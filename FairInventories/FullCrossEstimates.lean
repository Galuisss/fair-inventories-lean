import FairInventories.FullLedger

namespace FairInventories.FullSupport

variable {G : Type*} [Fintype G]

/-- Absolute owner value of the physical settlement trades, before cancellation. -/
theorem owner_trade_abs_sum_le (v d : G → ℝ) (trade : G → ℤ) (h : ℝ)
    (hh : 0 ≤ h) (htrade : ∀ z, |trade z| ≤ 5)
    (hd : ∀ z, trade z ≠ 0 → v z - h = h * d z) :
    (∑ z, |(v z - h) * (trade z : ℝ)|) ≤ 5 * h * ∑ z, |d z| := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : trade z = 0
  · simp only [hz, Int.cast_zero, mul_zero, abs_zero]; positivity
  have hbound : |(trade z : ℝ)| ≤ 5 := by exact_mod_cast htrade z
  calc
    |(v z - h) * (trade z : ℝ)| = h * |d z| * |(trade z : ℝ)| := by
      rw [hd z hz, abs_mul, abs_mul, abs_of_nonneg hh]
    _ ≤ h * |d z| * 5 := mul_le_mul_of_nonneg_left hbound (mul_nonneg hh (abs_nonneg _))
    _ = 5 * h * |d z| := by ring

theorem owner_trade_abs_lt_one (v d : G → ℝ) (trade : G → ℤ) (h : ℝ)
    (hh : 0 ≤ h ∧ h ≤ 1) (htrade : ∀ z, |trade z| ≤ 5)
    (hd : ∀ z, trade z ≠ 0 → v z - h = h * d z)
    (hsmall : (∑ z, |d z|) ≤ 1 / 64) :
    |∑ z, (v z - h) * (trade z : ℝ)| < 1 := by
  have hsum := owner_trade_abs_sum_le v d trade h hh.1 htrade hd
  have hzero : 0 ≤ ∑ z, |d z| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hprod := mul_le_mul_of_nonneg_right hh.2 hzero
  have habs := Finset.abs_sum_le_sum_abs (s := Finset.univ) (fun z => (v z - h) * (trade z : ℝ))
  nlinarith

/-- Comparing another observer to the owner costs at most ten copies of the
bid discrepancy per column, in addition to the owner's small trade value. -/
theorem observer_trade_abs_lt (u v d : G → ℝ) (trade : G → ℤ) (b : G) (h e : ℝ)
    (t : ℕ) (hcard : Fintype.card G ≤ t) (hh : 0 ≤ h ∧ h ≤ 1) (he : 0 ≤ e)
    (hb : v b = h) (hpayment : |u b - v b| ≤ e)
    (htrade : ∀ z, |trade z| ≤ 5)
    (hd : ∀ z, trade z ≠ 0 → v z - h = h * d z)
    (hcross : ∀ z, trade z ≠ 0 → |u z - v z| ≤ e)
    (hsmall : (∑ z, |d z|) ≤ 1 / 64) :
    |∑ z, (u z - u b) * (trade z : ℝ)| < 1 + 20 * t * e := by
  have own := owner_trade_abs_sum_le v d trade h hh.1 htrade hd
  have hpayment' : |u b - h| ≤ e := by simpa only [hb] using hpayment
  have error (z : G) : |((u z - v z) - (u b - h)) * (trade z : ℝ)| ≤ 10 * e := by
    by_cases hz : trade z = 0
    · simp [hz, he]
    have hdiff : |(u z - v z) - (u b - h)| ≤ 2 * e := by
      have ha := abs_sub (u z - v z) (u b - h)
      linarith [hcross z hz]
    have hbound : |(trade z : ℝ)| ≤ 5 := by exact_mod_cast htrade z
    rw [abs_mul]
    have hm := mul_le_mul hdiff hbound (abs_nonneg _) (by positivity : 0 ≤ 2 * e)
    nlinarith
  have absTerm (z : G) : |(u z - u b) * (trade z : ℝ)| ≤
      |(v z - h) * (trade z : ℝ)| + 10 * e := by
    calc
      _ = |(v z - h) * (trade z : ℝ) + ((u z - v z) - (u b - h)) * (trade z : ℝ)| := by
        congr 1; ring
      _ ≤ |(v z - h) * (trade z : ℝ)| +
          |((u z - v z) - (u b - h)) * (trade z : ℝ)| := abs_add_le _ _
      _ ≤ _ := by linarith [error z]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun z _ => absTerm z
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have habs := Finset.abs_sum_le_sum_abs (s := Finset.univ) (fun z => (u z - u b) * (trade z : ℝ))
  have hzero : 0 ≤ ∑ z, |d z| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hprod := mul_le_mul_of_nonneg_right hh.2 hzero
  have hcR : (Fintype.card G : ℝ) ≤ t := by exact_mod_cast hcard
  have hcardProd := mul_le_mul_of_nonneg_right hcR (by positivity : 0 ≤ 10 * e)
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have hte := mul_nonneg ht0 he
  nlinarith

/-- The two within-class cheapest-payment inequalities control the difference
between the payment prices of the observer's and owner's classes. -/
theorem payment_price_difference {hi hj δ e ubi ubj vbi vbj : ℝ}
    (hij : hi - 2 * δ ≤ ubj) (hji : hj - 2 * δ ≤ vbi)
    (hui : ubi = hi) (hvj : vbj = hj)
    (hei : |ubi - vbi| ≤ e) (hej : |ubj - vbj| ≤ e) :
    |hi - hj| ≤ e + 2 * δ := by
  obtain ⟨hli, hui'⟩ := abs_le.mp hei
  obtain ⟨hlj, huj⟩ := abs_le.mp hej
  apply abs_le.mpr
  constructor <;> linarith

theorem payment_error_bound {u h Q C e : ℝ} (hprice : |u - h| ≤ e)
    (hQ : |Q| ≤ C) (he : 0 ≤ e) : |(u - h) * Q| ≤ C * e := by
  rw [abs_mul]
  have hm := mul_le_mul hprice hQ (abs_nonneg _) he
  nlinarith

theorem payment_error_coefficient {u h Q e m : ℝ} {t : ℕ}
    (hprice : |u - h| ≤ e)
    (hQ : |Q| ≤ (residualBound t + 1) / m + t + 3) (he : 0 ≤ e) :
    |(u - h) * Q| ≤ ((residualBound t + 1) / m + t + 3) * e :=
  payment_error_bound hprice hQ he

theorem payment_quantity_bound (q H shift : ℤ) {t : ℕ} {m : ℝ}
    (hq : |(q : ℝ) - H| ≤ (residualBound t + 1) / m + 2)
    (hshift : -(t : ℤ) - 1 ≤ shift ∧ shift ≤ 0) :
    |((q - H + shift : ℤ) : ℝ)| ≤ (residualBound t + 1) / m + t + 3 := by
  have hlo : -(t : ℝ) - 1 ≤ shift := by exact_mod_cast hshift.1
  have hhi : (shift : ℝ) ≤ 0 := by exact_mod_cast hshift.2
  have hs : |(shift : ℝ)| ≤ t + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have ht := abs_add_le ((q : ℝ) - H) (shift : ℝ)
  push_cast
  linarith

end FairInventories.FullSupport
