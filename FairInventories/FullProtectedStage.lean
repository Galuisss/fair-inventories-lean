import FairInventories.FullClosed
import FairInventories.FullCoinRounding
import FairInventories.FullMaskedCorrections

namespace FairInventories.FullSupport

variable {A G : Type* } [Fintype A] [Nonempty A] [Fintype G] [DecidableEq G]

/-- Restrict physical trades to the columns on which the relative bids live. -/
theorem restrictTrade_effect_of_zero (Z : Finset G) (d : A → G → ℝ)
    (trade : A → G → ℤ) (hd : ∀ i z,z ∉ Z → d i z = 0) (i j : A) :
    (∑ z,d i z * ((restrictTrade Z trade j z:ℝ)-(restrictTrade Z trade i z:ℝ))) =
      ∑ z,d i z * ((trade j z:ℝ)-(trade i z:ℝ)) := by
  classical
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : z ∈ Z
  · simp only [restrictTrade,ite_eq_left hz]
  · simp [restrictTrade,hz,hd i z hz]

/-- Actual payments, released copies, and settlement trades for the protected
class, including the whole-payment correction and its inventory residue. -/
structure ProtectedStage (d : A → G → ℝ) (α : A → ℝ) (w : A)
    (Z : Finset G) (m : ℝ) (t : ℕ) where
  q : A → ℤ
  trade : A → G → ℤ
  released : G → ℤ
  shift : ℤ
  tail : ℤ
  residue : Fin (Fintype.card A)
  q_sum : ∑ i,q i = Fintype.card A * (reserve t m:ℤ)-residue.val
  released_bounds : ∀ z,0 ≤ released z ∧ released z < Fintype.card A
  trade_sum : ∀ z,∑ i,trade i z = -released z
  trade_off : ∀ i z,z ∉ Z → trade i z = 0
  released_off : ∀ z,z ∉ Z → released z = 0
  trade_bound : ∀ i z,|trade i z| ≤ 4
  shift_eq : shift = ((residue.val:ℤ)-∑ z,released z)/Fintype.card A
  tail_eq : tail = ((residue.val:ℤ)-∑ z,released z)%Fintype.card A
  shift_bounds : -(t:ℤ) ≤ shift ∧ shift ≤ 0
  tail_bounds : 0 ≤ tail ∧ tail < Fintype.card A
  payment_balance : (∑ i,(q i-∑ z,trade i z + shift)) + tail = Fintype.card A * (reserve t m:ℤ)
  payment_nonneg : ∀ i,0 ≤ q i-∑ z,trade i z + shift
  q_bound : ∀ i,|(q i:ℝ)-(reserve t m:ℝ)| ≤ (residualBound t + 1)/m + 2
  rounding_bound : ∀ i,|(q i:ℝ)-(reserve t m:ℝ)-(∑ j,α j)/Fintype.card A + α i| ≤ 2
  comparison : ∀ i j,(q j:ℝ) + α j-((q i:ℝ) + α i) +
    (∑ z,d i z * ((trade j z:ℝ)-(trade i z:ℝ))) ≤ 1-deviation d i
  protected_comparison : ∀ i,(q w:ℝ) + α w-((q i:ℝ) + α i) +
    (∑ z,d i z * ((trade w z:ℝ)-(trade i z:ℝ))) ≤ 0

/-- The protected state uses only the given prices and actual closed-settlement
construction; its released stock is supported on the correction columns. -/
theorem exists_protected_stage (d : A → G → ℝ) (h α : A → ℝ) (w : A)
    (Z : Finset G) (m : ℝ) (t : ℕ) (hm : 0 < m) (hh : ∀ i,m ≤ h i)
    (hα : ∀ i,0 ≤ α i ∧ h i * α i ≤ residualBound t)
    (ht : 1 ≤ t) (hcard : Fintype.card G ≤ t)
    (hd : ∀ i z,z ∉ Z → d i z = 0) (he : ∀ i,deviation d i ≤ 1/64) :
    Nonempty (ProtectedStage d α w Z m t) := by
  classical
  obtain ⟨q,v,hq,hscore,hqBound,hround⟩ := protected_coin_rounding w h α m
    (residualBound t) (reserve t m) hm hh hα
  let score (i : A) : ℝ := q i + α i
  have minScore (i : A) : score w ≤ score i := (hscore i).1
  have span (i j : A) : score j ≤ score i + 1 := by
    dsimp [score]
    linarith [(hscore j).2,(hscore i).1]
  obtain ⟨T,r,hr,hsum,hbound,hcompare,hprotected⟩ := protected_settlement d score w minScore span he
  let trade := restrictTrade Z T
  let released (z : G) : ℤ := if z ∈ Z then r z else 0
  let shift : ℤ := ((v.val:ℤ)-∑ z,released z)/Fintype.card A
  let tail : ℤ := ((v.val:ℤ)-∑ z,released z)%Fintype.card A
  have hrBounds (z : G) : 0 ≤ released z ∧ released z < Fintype.card A := by
    have hn : (0:ℤ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α:= A)
    by_cases hz : z ∈ Z
    · simpa [released,hz] using hr z
    · simp [released,hz,Fintype.card_pos]
  have tradeSum (z : G) : ∑ i,trade i z = -released z := by
    rw [restrictTrade_sum]
    by_cases hz : z ∈ Z <;> simp [released,hz,hsum]
  have tradeBound : ∀ i z,|trade i z| ≤ 4 := restrictTrade_bound Z T (by norm_num) hbound
  have hn : (0:ℤ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α:= A)
  have hv : 0 ≤ (v.val:ℤ) ∧ (v.val:ℤ) < Fintype.card A := ⟨by positivity,by exact_mod_cast v.isLt⟩
  have exportBounds := protected_export_bounds released hn hv hrBounds
  have shiftBounds : -(t:ℤ) ≤ shift ∧ shift ≤ 0 := by
    have hct : (Fintype.card G:ℤ) ≤ t := by exact_mod_cast hcard
    constructor
    · change -(t:ℤ) ≤ ((v.val:ℤ)-∑ z,released z)/Fintype.card A
      linarith [exportBounds.1]
    · exact exportBounds.2.1
  have qBound (i : A) : |(q i:ℝ)-(reserve t m:ℝ)| ≤ (residualBound t + 1)/m + 2 := by
    have hqi : |(q i:ℝ)-(reserve t m:ℝ)| ≤ residualBound t/m + 2 := by
      simpa only [Int.cast_natCast] using hqBound i
    have hdiv : residualBound t/m ≤ (residualBound t+1)/m :=
      div_le_div_of_nonneg_right (by linarith) hm.le
    linarith
  have paymentNonneg (i : A) : 0 ≤ q i-∑ z,trade i z + shift := by
    apply reserve_payment_nonneg (t:= t) (m:= m) (q i) shift (trade i) hcard (qBound i)
    · intro z; have hb := (abs_le.mp (tradeBound i z)).2; omega
    · linarith [shiftBounds.1]
  refine ⟨{
    q := q
    trade := trade
    released := released
    shift := shift
    tail := tail
    residue := v
    q_sum := hq
    released_bounds := hrBounds
    trade_sum := tradeSum
    trade_off := by intro i z hz; simp [trade,restrictTrade,hz]
    released_off := by intro z hz; simp [released,hz]
    trade_bound := tradeBound
    shift_eq := rfl
    tail_eq := rfl
    shift_bounds := shiftBounds
    tail_bounds := exportBounds.2.2
    payment_balance := protected_export_balance q trade released (reserve t m) v.val hq tradeSum
    payment_nonneg := paymentNonneg
    q_bound := qBound
    rounding_bound := by intro i; simpa only [Int.cast_natCast] using hround i
    comparison := ?_
    protected_comparison := ?_
  }⟩
  · intro i j
    rw [restrictTrade_effect_of_zero Z d T hd]
    exact hcompare i j
  · intro i
    rw [restrictTrade_effect_of_zero Z d T hd]
    exact hprotected i

end FairInventories.FullSupport
