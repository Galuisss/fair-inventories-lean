import FairInventories.FullMultiStages
import FairInventories.FullCrossLedger
import FairInventories.FullCrossEstimates

namespace FairInventories.FullSupport

variable {A G : Type*} [Fintype A] [Nonempty A] [Fintype G] [DecidableEq A] [DecidableEq G]
variable {a : A → G → ℝ} {c : G} {t : ℕ} {m P : ℝ}
    {B : BankProfile a t m P} {k : G → ℕ} {p : G → ℝ} {U : MultiSetup a c B k p}

theorem abs_bid_le_activeGap (a : A → G → ℝ) (c : G) (S : Finset G) (i j : A)
    (z : G) (hz : z ∈ insert c S) : |a i z - a j z| ≤ activeGap a c S i j :=
  Finset.le_sup' (fun z => |a i z - a j z|) hz

theorem activeGap_nonneg (a : A → G → ℝ) (c : G) (S : Finset G) (i j : A) :
    0 ≤ activeGap a c S i j :=
  (abs_nonneg _).trans (abs_bid_le_activeGap a c S i j c (Finset.mem_insert_self _ _))

theorem MultiSetup.same_support_price_difference (U : MultiSetup a c B k p)
    (hm : 0 < m) (hc : ∀ i, a i c = 1) (ha : ∀ i z, 0 ≤ a i z) (i j : A)
    (hsupport : ∀ z ∈ activeSet a c B.R k, a i z = 0 ↔ a j z = 0) :
    |U.price i - U.price j| ≤ activeGap a c (activeSet a c B.R k) i j + 2 * delta t m := by
  have hip : 0 < a i (U.pay (multiClassOf a c B k i)) := by
    rw [← U.price_eq i]
    exact hm.trans_le (U.price_bounds i).1
  have hjp : 0 < a j (U.pay (multiClassOf a c B k j)) := by
    rw [← U.price_eq j]
    exact hm.trans_le (U.price_bounds j).1
  have hijp : 0 < a i (U.pay (multiClassOf a c B k j)) := by
    rcases Finset.mem_insert.mp (U.pay_mem (multiClassOf a c B k j)) with hz | hz
    · rw [hz, hc]
      norm_num
    · apply lt_of_le_of_ne (ha i _)
      intro he
      exact hjp.ne' ((hsupport _ hz).mp he.symm)
  have hjip : 0 < a j (U.pay (multiClassOf a c B k i)) := by
    rcases Finset.mem_insert.mp (U.pay_mem (multiClassOf a c B k i)) with hz | hz
    · rw [hz, hc]
      norm_num
    · apply lt_of_le_of_ne (ha j _)
      intro he
      exact hip.ne' ((hsupport _ hz).mpr he.symm)
  exact payment_price_difference
    (U.cheap i _ (U.pay_mem _) hijp) (U.cheap j _ (U.pay_mem _) hjip)
    (U.price_eq i).symm (U.price_eq j).symm
    (abs_bid_le_activeGap a c _ i j _ (U.pay_mem _))
    (abs_bid_le_activeGap a c _ i j _ (U.pay_mem _))

theorem MultiRelease.purchase_support (R : MultiRelease a c B k p U) (j : A) (z : G)
    (hz : 0 < R.release.purchases j z) : z ∈ insert c (activeSet a c B.R k) := by
  have hs := R.release.complete z
  have hle := Finset.single_le_sum (fun i _ => Nat.zero_le (R.release.purchases i z)) (Finset.mem_univ j)
  have hsplit := R.release.split z
  apply R.release.support z
  omega

theorem MultiRelease.purchase_span (R : MultiRelease a c B k p U) (i j : A) (z : G)
    (hz : 0 < R.release.purchases j z) :
    a i z - a j z ≤ activeGap a c (activeSet a c B.R k) i j :=
  (le_abs_self _).trans (abs_bid_le_activeGap a c _ i j z (R.purchase_support j z hz))

theorem MultiRelease.shift_bounds (R : MultiRelease a c B k p U) (C : MultiClass a c B k) :
    -(t : ℤ) - 1 ≤ R.shift C ∧ R.shift C ≤ 0 := by
  classical
  by_cases hC : C = U.protectedClass
  · simp only [MultiRelease.shift, ite_eq_left hC]
    constructor
    · linarith [R.protectedStage.shift_bounds.1]
    · exact R.protectedStage.shift_bounds.2
  · simp only [MultiRelease.shift, ite_eq_right hC]
    constructor <;> omega

theorem MultiStages.ledgerT_error (R : MultiRelease a c B k p U)
    (F : MultiCash a c B k p U R.income R.release.face R.shift) (S : MultiStages R F)
    (hm : 0 < m) (i : A) :
    |globalLedgerT F.accounts.X (fun j => F.charge (multiClassOf a c B k j)) (reserve t m)
      (fun j => R.shift (multiClassOf a c B k j)) F.accounts.level S.q U.price R.income i -
      F.accounts.X - F.accounts.level i| ≤ chargeError t m + 4 := by
  let ξ := (S.q i : ℝ) - (reserve t m : ℝ) - multiMeanIncome a c B k R.income (multiClassOf a c B k i) + R.income i
  have hp : 0 ≤ U.price i := (hm.trans_le (U.price_bounds i).1).le
  have hround : |ξ| * |U.price i| ≤ 4 := by
    rw [abs_of_nonneg hp]
    exact S.rounding_bound (multiClassOf a c B k i) ⟨i, rfl⟩
  have hh := cash_ledger_error (X := (F.accounts.X : ℝ)) (level := (F.accounts.level i : ℝ))
    (charge := (F.charge (multiClassOf a c B k i) : ℝ)) (h := U.price i) (α := R.income i)
    (q := (S.q i : ℝ)) (H := (reserve t m : ℝ))
    (mean := multiMeanIncome a c B k R.income (multiClassOf a c B k i))
    (k := (R.shift (multiClassOf a c B k i) : ℝ)) (ξ := ξ) (D := chargeError t m)
    rfl (F.charge_error i) hround
  unfold globalLedgerT globalPaymentQuantity
  push_cast
  convert hh using 1 <;> congr 1 <;> ring

theorem MultiStages.trade_support (R : MultiRelease a c B k p U)
    (F : MultiCash a c B k p U R.income R.release.face R.shift) (S : MultiStages R F)
    (i : A) (z : G) (hz : S.trade i z ≠ 0) :
    z ∈ R.corrections.types (multiClassOf a c B k i) := by
  by_contra hn
  exact hz (S.trade_off i z hn)

theorem MultiStages.owner_trade_formula (R : MultiRelease a c B k p U)
    (F : MultiCash a c B k p U R.income R.release.face R.shift) (S : MultiStages R F)
    (hm : 0 < m) (i : A) (z : G) (hz : S.trade i z ≠ 0) :
    a i z - U.price i = U.price i * R.corrections.globalMatrix i z := by
  have hp : U.price i ≠ 0 := (hm.trans_le (U.price_bounds i).1).ne'
  rw [R.corrections.global_formula i z (S.trade_support R F i z hz)]
  field_simp

theorem MultiStages.owner_trade_small (R : MultiRelease a c B k p U)
    (F : MultiCash a c B k p U R.income R.release.face R.shift) (S : MultiStages R F)
    (hm : 0 < m) (i : A) :
    |globalLedgerS a (fun j => U.pay (multiClassOf a c B k j)) S.trade i i| < 1 := by
  unfold globalLedgerS
  rw [← U.price_eq i]
  exact owner_trade_abs_lt_one (a i) (R.corrections.globalMatrix i) (S.trade i) (U.price i)
    ⟨(hm.trans_le (U.price_bounds i).1).le, (U.price_bounds i).2⟩
    (S.trade_bound i) (S.owner_trade_formula R F hm i) (R.corrections.global_deviation i)

theorem MultiStages.observer_trade_small (R : MultiRelease a c B k p U)
    (F : MultiCash a c B k p U R.income R.release.face R.shift) (S : MultiStages R F)
    (hcard : Fintype.card G ≤ t) (hm : 0 < m) (i j : A) :
    |globalLedgerS a (fun l => U.pay (multiClassOf a c B k l)) S.trade i j| <
      1 + 20 * t * activeGap a c (activeSet a c B.R k) i j := by
  apply observer_trade_abs_lt (a i) (a j) (R.corrections.globalMatrix j) (S.trade j)
    (U.pay (multiClassOf a c B k j)) (U.price j) (activeGap a c (activeSet a c B.R k) i j) t hcard
    ⟨(hm.trans_le (U.price_bounds j).1).le, (U.price_bounds j).2⟩
    (activeGap_nonneg a c _ i j) (U.price_eq j).symm
    (abs_bid_le_activeGap a c _ i j _ (U.pay_mem _)) (S.trade_bound j)
    (S.owner_trade_formula R F hm j)
  · intro z hz
    exact abs_bid_le_activeGap a c _ i j z
      (Finset.mem_insert_of_mem ((R.corrections.subset _) (S.trade_support R F j z hz)))
  · exact R.corrections.global_deviation j

theorem MultiStages.payment_error_bound (R : MultiRelease a c B k p U)
    (F : MultiCash a c B k p U R.income R.release.face R.shift) (S : MultiStages R F)
    (i j : A) :
    |globalLedgerP a (fun l => U.pay (multiClassOf a c B k l)) (reserve t m)
      (fun l => R.shift (multiClassOf a c B k l)) S.q U.price i j| ≤
      ((residualBound t + 1) / m + t + 3) * activeGap a c (activeSet a c B.R k) i j := by
  apply payment_error_coefficient
  · rw [U.price_eq j]
    exact abs_bid_le_activeGap a c _ i j _ (U.pay_mem _)
  · exact payment_quantity_bound (S.q j) (reserve t m) (R.shift (multiClassOf a c B k j))
      (S.q_bound j) (R.shift_bounds _)
  · exact activeGap_nonneg a c _ i j

end FairInventories.FullSupport
