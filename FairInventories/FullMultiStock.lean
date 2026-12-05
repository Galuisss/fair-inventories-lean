import FairInventories.FullMultiStages
import FairInventories.FullBaseGuarantees
import FairInventories.FullGlobalStock
import FairInventories.FullCrossLedger

namespace FairInventories.FullSupport

open StableEF

variable {A G : Type*} [Fintype A] [Nonempty A] [Fintype G]
    [DecidableEq A] [DecidableEq G]
variable {a : A → G → ℝ} {c : G} {t : ℕ} {m P : ℝ}
    {B : BankProfile a t m P} {k : G → ℕ} {p : G → ℝ} {U : MultiSetup a c B k p}
    {R : MultiRelease a c B k p U}
    {F : MultiCash a c B k p U R.income R.release.face R.shift}

noncomputable abbrev MultiStages.signedBundle (S : MultiStages R F) : A → G → ℤ :=
  multiSettledBundle R F S

noncomputable def MultiStages.correction (S : MultiStages R F) : A → G → ℤ :=
  paymentAdjustment (multiClassOf a c B k) U.pay (reserve t m) S.q R.shift S.trade

theorem MultiStages.signedBundle_eq (S : MultiStages R F) (i : A) :
    S.signedBundle i = fun z =>
      (inventoryBase a c B.R k (activeSet a c B.R k) t m B.θ B.u i z : ℤ) +
      (U.awards.bundle i z : ℤ) + (R.release.purchases i z : ℤ) + S.correction i z +
      (Pi.single c (F.accounts.cash i : ℤ) : G → ℤ) z := by
  funext z
  simp only [MultiStages.signedBundle, multiSettledBundle, globalSettledBundle, settledBundle, MultiStages.correction,
    paymentAdjustment, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Nat.cast_add, Nat.cast_zero,
    add_zero, F.accounts.cash_cast]
  simp only [Pi.single_apply]
  split_ifs <;> ring

set_option maxHeartbeats 800000 in
theorem MultiStages.signedBundle_nonneg (S : MultiStages R F)
    (hm : 0 < m) (hc : ∀ i, a i c = 1) (ha : ∀ i z, 0 ≤ a i z) :
    ∀ i z, 0 ≤ S.signedBundle i z := by
  classical
  intro i z
  let f := multiClassOf a c B k
  let base := inventoryBase a c B.R k (activeSet a c B.R k) t m B.θ B.u
  let b := U.pay (f i)
  have payOff : S.trade i b = 0 := S.trade_off i b (R.corrections.payment_off (f i))
  have M0 : (0 : ℤ) ≤ base i z := by positivity
  have A0 : (0 : ℤ) ≤ U.awards.bundle i z := by positivity
  have P0 : (0 : ℤ) ≤ R.release.purchases i z := by positivity
  have cash0 : (0 : ℤ) ≤ (Pi.single c (F.accounts.cash i : ℤ) : G → ℤ) z := by
    by_cases hz : z = c <;> simp [hz, Pi.single_eq_of_ne]
  rw [S.signedBundle_eq]
  by_cases hz : z = b
  · have hreserve := U.payment_reserve a c hm hc i
    have reserveZ : (reserve t m : ℤ) ≤ base i b := by exact_mod_cast hreserve
    subst z
    have payNonneg := S.payment_nonneg i
    change 0 ≤ (base i b : ℤ) + U.awards.bundle i b + R.release.purchases i b +
      (S.trade i b + (Pi.single b (S.q i - reserve t m - (∑ z, S.trade i z) + R.shift (f i)) : G → ℤ) b) +
      (Pi.single c (F.accounts.cash i : ℤ) : G → ℤ) b
    simp only [Pi.single_eq_same, payOff]
    linarith
  · have MT : (0 : ℤ) ≤ (base i z : ℤ) + S.trade i z := by
      by_cases hzZ : z ∈ R.corrections.types (f i)
      · have hh := inventoryBase_class_correction_reserve a c B k U.price ha (f i) ⟨i,rfl⟩ z
          (by rw [← R.corrections.types_eq]; exact hzZ)
        change reserve t m + 10 ≤ base i z at hh
        have M5 : (5 : ℤ) ≤ base i z := by exact_mod_cast (show 5 ≤ base i z by omega)
        linarith [(abs_le.mp (S.trade_bound i z)).1]
      · rw [S.trade_off i z hzZ, add_zero]
        exact M0
    change 0 ≤ (base i z : ℤ) + U.awards.bundle i z + R.release.purchases i z +
      (S.trade i z + (Pi.single b (S.q i - reserve t m - (∑ z, S.trade i z) + R.shift (f i)) : G → ℤ) z) +
      (Pi.single c (F.accounts.cash i : ℤ) : G → ℤ) z
    rw [Pi.single_eq_of_ne hz]
    linarith

private theorem filter_class_sum {C : Type*} [DecidableEq C] (f : A → C)
    (C₁ : C) (g : A → ℤ) :
    (∑ i ∈ Finset.univ.filter (fun i => f i = C₁), g i) = ∑ i : {i : A // f i = C₁}, g i :=
  Finset.sum_subtype _ (by simp) g

set_option maxHeartbeats 800000 in
theorem MultiStages.correction_total (S : MultiStages R F) (z : G) :
    (∑ i, S.correction i z) = -(R.release.released z : ℤ) := by
  classical
  let f := multiClassOf a c B k
  let released (C : MultiClass a c B k) (z : G) : ℤ :=
    if C = U.protectedClass then R.protectedStage.released z else 0
  have ht (C) (z) : (∑ i ∈ Finset.univ.filter (fun i => f i = C), S.trade i z) = -released C z := by
    rw [filter_class_sum]
    have hs := S.trade_sum C z
    by_cases hC : C = U.protectedClass <;> simpa [released, hC] using hs
  have hp (C) : (∑ i ∈ Finset.univ.filter (fun i => f i = C),
      (S.q i - (∑ z, S.trade i z) + R.shift C)) + R.tail C =
      ((Finset.univ.filter (fun i => f i = C)).card : ℤ) * (reserve t m : ℤ) := by
    rw [filter_class_sum]
    have hs := S.payment_balance C
    simpa only [Fintype.card_subtype] using hs
  have hs := adjustment_total f U.pay (reserve t m) S.q R.shift S.trade released R.tail ht hp z
  have sumReleased : (∑ C, released C z) = R.protectedStage.released z := by simp [released]
  have sumTail : (∑ C ∈ Finset.univ.filter (fun C => U.pay C = z), R.tail C) =
      if z = U.pay U.protectedClass then R.protectedStage.tail else 0 := by
    rw [Finset.sum_filter]
    calc
      _ = ∑ C, if C = U.protectedClass then
          (if z = U.pay U.protectedClass then R.protectedStage.tail else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro C _
        by_cases hC : C = U.protectedClass
        · subst C; simp [MultiRelease.tail, eq_comm]
        · simp [MultiRelease.tail, hC]
      _ = _ := by simp
  change (∑ i, S.correction i z) = _ at hs
  rw [sumReleased, sumTail] at hs
  rw [R.release_cast]
  linarith

set_option maxHeartbeats 800000 in
theorem MultiStages.signedBundle_stock (S : MultiStages R F)
    (hc : ∀ i, a i c = 1) (ha : ∀ i z, 0 ≤ a i z) (z : G) :
    (∑ i, S.signedBundle i z) + R.release.ignored z = k z := by
  classical
  let base := inventoryBase a c B.R k (activeSet a c B.R k) t m B.θ B.u
  let remaining := remainingInventory a c B.R k (activeSet a c B.R k)
  have baseCoin : (∑ i, base i c) = (∑ z ∈ activeSet a c B.R k, B.K z) +
      Fintype.card A * reserve t m := by
    rw [inventoryBase_coin a c B.R k _ t m B.θ B.u]
    · congr 1
      apply Finset.sum_congr rfl; intro z hz
      obtain ⟨_, hp, hb, _⟩ := (activeSet_spec a c B.R k z).mp hz
      exact (B.candidate z hp hb).2.symm
    · intro hz; exact ((activeSet_spec a c B.R k c).mp hz).1 rfl
    · exact hc
    · exact ha
  have cashSum : (∑ i, (F.accounts.cash i : ℤ)) = multiFreeCoins a c B k := by
    rw [← Nat.cast_sum, F.accounts.cash_sum, Int.toNat_of_nonneg F.K_nonneg]
  have cashTerm : (∑ i, (Pi.single c (F.accounts.cash i : ℤ) : G → ℤ) z) =
      if z = c then multiFreeCoins a c B k else 0 := by
    by_cases hz : z = c <;> simp [hz, Pi.single_eq_of_ne, cashSum]
  simp_rw [S.signedBundle_eq]
  simp only [Finset.sum_add_distrib, S.correction_total, cashTerm]
  have aStock : (∑ i, (U.awards.bundle i z : ℤ)) = remaining z := by
    exact_mod_cast U.awards.complete z
  have pStock : (∑ i, (R.release.purchases i z : ℤ)) = R.release.valued z := by
    exact_mod_cast R.release.complete z
  rw [aStock, pStock]
  have split : (R.release.valued z : ℤ) + R.release.ignored z = R.release.released z := by
    exact_mod_cast R.release.split z
  by_cases hz : z = c
  · subst z
    rw [if_pos rfl]
    have remCoin : remaining c = 0 := by simp [remaining, remainingInventory]
    rw [remCoin]
    have hb : (∑ i, (base i c : ℤ)) = (∑ z ∈ activeSet a c B.R k, (B.K z : ℤ)) +
        Fintype.card A * (reserve t m : ℤ) := by exact_mod_cast baseCoin
    change (∑ i, (base i c : ℤ)) + _ + _ + _ + _ + _ = _
    rw [hb]
    simp only [multiFreeCoins]
    omega
  · rw [ite_eq_right hz]
    have hb := inventoryBase_complete_noncoin a c B k ha hz
    have hbZ : (∑ i, (base i z : ℤ)) + remaining z = k z := by exact_mod_cast hb
    change (∑ i, (base i z : ℤ)) + _ + _ + _ + _ + _ = _
    omega

noncomputable def MultiStages.allocation (S : MultiStages R F) (i : A) (z : G) : ℕ :=
  (S.signedBundle i z).toNat

theorem MultiStages.allocation_cast (S : MultiStages R F)
    (hm : 0 < m) (hc : ∀ i, a i c = 1) (ha : ∀ i z, 0 ≤ a i z) (i : A) (z : G) :
    (S.allocation i z : ℤ) = S.signedBundle i z :=
  Int.toNat_of_nonneg (S.signedBundle_nonneg hm hc ha i z)

theorem MultiStages.allocation_stock (S : MultiStages R F)
    (hm : 0 < m) (hc : ∀ i, a i c = 1) (ha : ∀ i z, 0 ≤ a i z) (z : G) :
    (∑ i, S.allocation i z) + R.release.ignored z = k z := by
  have hs := S.signedBundle_stock hc ha z
  exact_mod_cast (show (∑ i, (S.allocation i z : ℤ)) + R.release.ignored z = k z by
    simpa only [S.allocation_cast hm hc ha] using hs)

theorem MultiStages.allocation_complete (S : MultiStages R F)
    (hm : 0 < m) (hc : ∀ i, a i c = 1) (ha : ∀ i z, 0 ≤ a i z) :
    Complete S.allocation (fun z => k z - R.release.ignored z) := by
  intro z
  have hs := S.allocation_stock hm hc ha z
  change (∑ i, S.allocation i z) = k z - R.release.ignored z
  omega

theorem MultiStages.allocation_util (S : MultiStages R F)
    (hm : 0 < m) (hc : ∀ i, a i c = 1) (ha : ∀ i z, 0 ≤ a i z) (i j : A) :
    util (a i) (S.allocation j) = intUtil (a i) (S.signedBundle j) := by
  rw [← intUtil_natCast]
  exact congrArg _ (funext (S.allocation_cast hm hc ha j))

end FairInventories.FullSupport
