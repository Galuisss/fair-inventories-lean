import FairInventories.FullProtectedStage

namespace FairInventories.FullSupport

variable {A G : Type*} [Fintype A] [Nonempty A] [Fintype G] [DecidableEq G]

/-- Ordinary-class rounding and physical closed trades for prescribed coin levels. -/
structure OrdinaryStage (d : A → G → ℝ) (h α : A → ℝ) (upper : A → Prop)
    [DecidablePred upper] (Z : Finset G) (m : ℝ) (t : ℕ) where
  q : A → ℤ
  optionPrice : A → ℝ
  trade : A → G → ℤ
  q_sum : (∑ i, q i) = Fintype.card A * (reserve t m : ℤ)
  option_preference : ∀ i j,
    (if upper j then 1 / h i else 0) - optionPrice j ≤
      (if upper i then 1 / h i else 0) - optionPrice i
  trade_sum : ∀ z, (∑ i, trade i z) = 0
  trade_off : ∀ i z, z ∉ Z → trade i z = 0
  trade_bound : ∀ i z, |trade i z| ≤ 5
  payment_balance : (∑ i, (q i - ∑ z, trade i z)) = Fintype.card A * (reserve t m : ℤ)
  payment_nonneg : ∀ i, 0 ≤ q i - ∑ z, trade i z
  q_bound : ∀ i, |(q i : ℝ) - (reserve t m : ℝ)| ≤ (residualBound t + 1) / m + 1
  rounding_bound : ∀ i,
    |(q i : ℝ) - (reserve t m : ℝ) - (∑ j, α j) / Fintype.card A + α i| * h i ≤ 4
  comparison : ∀ i j,
    ((q j : ℝ) + α j + optionPrice j) - ((q i : ℝ) + α i + optionPrice i) +
      (∑ z, d i z * ((trade j z : ℝ) - (trade i z : ℝ))) ≤ 1 - deviation d i

theorem exists_ordinary_stage (d : A → G → ℝ) (h α : A → ℝ)
    (upper : A → Prop) [DecidablePred upper] (Z : Finset G) (m : ℝ) (t : ℕ)
    (hm : 0 < m) (hh : ∀ i, m ≤ h i ∧ h i ≤ 1)
    (hclose : ∀ i j, h i ≤ 2 * h j)
    (hα : ∀ i, 0 ≤ α i ∧ h i * α i ≤ residualBound t)
    (hcard : Fintype.card G ≤ t)
    (horder : ∀ i j, upper i → ¬ upper j → h i ≤ h j)
    (hd : ∀ i z, z ∉ Z → d i z = 0) (he : ∀ i, deviation d i ≤ 1 / 64) :
    Nonempty (OrdinaryStage d h α upper Z m t) := by
  classical
  obtain ⟨ℓ, q, hq, hoption, hspan, hqBound, hround⟩ := ordinary_coin_rounding h α upper m
    (residualBound t) (reserve t m) hm hh hclose hα horder
  let score (i : A) : ℝ := q i + α i + ℓ i
  obtain ⟨T, hsum, hbound, hcompare⟩ := closed_settlement d score (fun i j => hspan j i) he
  let trade := restrictTrade Z T
  have tradeSum (z : G) : (∑ i, trade i z) = 0 := by
    rw [restrictTrade_sum]
    by_cases hz : z ∈ Z <;> simp [hz, hsum]
  have tradeBound : ∀ i z, |trade i z| ≤ 5 := restrictTrade_bound Z T (by norm_num) hbound
  have qBound (i : A) : |(q i : ℝ) - (reserve t m : ℝ)| ≤ (residualBound t + 1) / m + 1 := by
    simpa only [Int.cast_natCast] using hqBound i
  have paymentNonneg (i : A) : 0 ≤ q i - ∑ z, trade i z := by
    have hp := reserve_payment_nonneg (t := t) (m := m) (q i) 0 (trade i) hcard
      (by linarith [qBound i]) (fun z => (abs_le.mp (tradeBound i z)).2) (by omega)
    simpa only [add_zero] using hp
  refine ⟨{
    q := q
    optionPrice := ℓ
    trade := trade
    q_sum := hq
    option_preference := hoption
    trade_sum := tradeSum
    trade_off := by intro i z hz; simp [trade, restrictTrade, hz]
    trade_bound := tradeBound
    payment_balance := ?_
    payment_nonneg := paymentNonneg
    q_bound := qBound
    rounding_bound := by intro i; simpa only [Int.cast_natCast] using hround i
    comparison := ?_
  }⟩
  · rw [Finset.sum_sub_distrib, Finset.sum_comm (f := fun i z => trade i z)]
    simp [tradeSum, hq]
  · intro i j
    rw [restrictTrade_effect_of_zero Z d T hd]
    exact hcompare i j

end FairInventories.FullSupport
