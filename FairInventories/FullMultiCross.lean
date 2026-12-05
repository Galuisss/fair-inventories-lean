import FairInventories.FullMultiCrossEstimates
import FairInventories.FullBaseGuarantees

namespace FairInventories.FullSupport

open StableEF
variable {A G : Type*} [Fintype A] [Nonempty A] [Fintype G] [DecidableEq A] [DecidableEq G]
variable {a : A → G → ℝ} {c : G} {t : ℕ} {m P : ℝ}
    {B : BankProfile a t m P} {k : G → ℕ} {p : G → ℝ} {U : MultiSetup a c B k p}

set_option maxHeartbeats 1000000 in
theorem MultiStages.cross_fairness (R : MultiRelease a c B k p U)
    (F : MultiCash a c B k p U R.income R.release.face R.shift) (S : MultiStages R F)
    (ht : 1 ≤ t) (hcard : Fintype.card G ≤ t) (hm : 0 < m) (hm1 : m ≤ 1)
    (hc : ∀ i, a i c = 1) (ha : ∀ i z, 0 ≤ a i z)
    (i j : A) (hclass : multiClassOf a c B k i ≠ multiClassOf a c B k j)
    (ignored : G → ℕ)
    (hcount : ∀ z ∈ activeSet a c B.R k, ignored z ≤ Fintype.card A)
    (hoff : ∀ z, z ∉ activeSet a c B.R k → ignored z = 0)
    (htarget : ∀ z, 0 < ignored z → a j z = 0) :
    intUtil (a i) (multiSettledBundle R F S j) + util (a i) ignored <
      intUtil (a i) (multiSettledBundle R F S i) := by
  classical
  let active := activeSet a c B.R k
  let e := activeGap a c active i j
  let sameSupport := ∀ z ∈ active, a i z = 0 ↔ a j z = 0
  let extra : ℝ := if sameSupport then 0 else residualBound t
  let cover : ℝ := if sameSupport then 0 else zeroBonus t
  have he : 0 ≤ e := activeGap_nonneg a c active i j
  have hδ : 0 ≤ delta t m := (delta_pos ht hm).le
  have hbatch (j : A) : U.price j * U.awards.batch.income j ≤ residualBound t := by
    have hb := U.batch_income_bound j
    have hsub : ((t - 1 : ℕ) : ℝ) ≤ t := by exact_mod_cast Nat.sub_le t 1
    dsimp [residualBound]
    nlinarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hAj : globalLedgerA a (fun i => U.awards.bundle i + R.release.purchases i)
      (fun i => U.awards.face i + R.release.face i) U.price R.income i j ≤
      (e + 2 * delta t m) * residualBound t / m +
      t * delta t m * (1 + (1 + delta t m) / m) + t * e + extra := by
    change util (a i) (U.awards.bundle j + R.release.purchases j) -
      (U.awards.face j + R.release.face j : ℤ) - U.price j *
        (U.awards.income j + R.release.income j) ≤ _
    by_cases hs : sameSupport
    · have hh := combined_payment_bound U.awards R.release i j e (residualBound t)
        hm (U.price_bounds j).1 hδ he hcard (hbatch j)
        (U.same_support_price_difference hm hc ha i j hs)
        (fun z hz => R.purchase_span i j z hz)
      simpa only [extra, ite_eq_left hs, add_zero, mul_assoc] using hh
    · have hcoin : remainingInventory a c B.R k active c = 0 := by simp [remainingInventory]
      have hcnum := noncoin_priced_type_count p (remainingInventory a c B.R k active) c t hcoin hcard
      have hnum : (Finset.univ.filter (fun z => 0 < highAwardStock p
          (remainingInventory a c B.R k active) z)).card ≤ t - 1 := by omega
      have hh := combined_face_bound U.awards R.release i j e hm
        (hm.trans_le (U.price_bounds j).1).le hδ he hcard hnum ht
        (release_surplus_small ht hm hm1) (fun z hz => R.purchase_span i j z hz)
      have hbase : 0 ≤ (e + 2 * delta t m) * residualBound t / m +
          t * delta t m * (1 + (1 + delta t m) / m) := by
        unfold residualBound
        positivity
      simp only [extra, ite_eq_right hs]
      linarith
  have hcover : extra ≤ cover := by
    by_cases hs : sameSupport
    · simp [extra, cover, hs]
    · simp only [extra, cover, ite_eq_right hs]
      simp only [residualBound, zeroBonus, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      linarith
  have hmargin := inventoryBase_tail_margin a c B.R k active B.θ B.u ignored ht hm hc ha
    (fun i z hz => (delta_le_m ht hm).trans ((B.u_lower z).trans (B.u_le i z hz.ne')))
    (fun z _ => B.u_pos z) (fun i z _ hz => B.u_le i z hz) i j hclass hcount hoff htarget
  apply globalSettledBundle_cross_ef a
    (inventoryBase a c B.R k active t m B.θ B.u)
    (fun i => U.awards.bundle i + R.release.purchases i) c
    (fun i => U.pay (multiClassOf a c B k i)) F.accounts.X
    (fun i => F.charge (multiClassOf a c B k i)) (reserve t m)
    (fun i => R.shift (multiClassOf a c B k i)) F.accounts.level
    (fun i => U.awards.face i + R.release.face i) S.q S.trade U.price R.income hc
    (fun i => (U.price_eq i).symm) i j ignored t m e extra cover ht hm he
    (F.accounts.level_bounds i).1 (F.accounts.level_bounds j).2
    (S.ledgerT_error R F hm i) (S.ledgerT_error R F hm j)
  · exact combined_owner_surplus_nonneg U.awards R.release i
  · exact hAj
  · exact S.payment_error_bound R F i j
  · exact S.owner_trade_small R F hm i
  · exact S.observer_trade_small R F hcard hm i j
  · exact hcover
  · exact hmargin.le

end FairInventories.FullSupport
