import FairInventories.FullBatchAllocation
import FairInventories.FullPoolSettlement

namespace FairInventories
namespace FullSupport

open scoped BigOperators

variable {A G : Type*} [Fintype A] [Fintype G] [DecidableEq A] [DecidableEq G]

noncomputable def commonValue (price : G → ℝ) (k : G → ℕ) : ℝ := ∑ z, price z * k z

def commonBundle (winner : A) (k : G → ℕ) : A → G → ℕ := fun i z => if i = winner then k z else 0

noncomputable def commonFace (winner : A) (V : ℝ) : A → ℤ := fun i => if i = winner then ⌊V⌋ else 0

noncomputable def commonIncome (winner : A) (h : A → ℝ) (V : ℝ) : A → ℝ :=
  fun i => if i = winner then (V - (⌊V⌋ : ℤ)) / h winner else 0

/-- A common-price batch, with its protected recipient and its exact face/income ledger. -/
structure CommonAward (a : A → G → ℝ) (h : A → ℝ) (k : G → ℕ) (winner : A) where
  bundle : A → G → ℕ
  face : A → ℤ
  income : A → ℝ
  complete : Complete bundle k
  bundle_eq : bundle = commonBundle winner k
  face_nonneg : ∀ i, 0 ≤ face i
  income_nonneg : ∀ i, 0 ≤ income i
  owner_value : ∀ i, util (a i) (bundle i) = face i + h i * income i
  observer_value : ∀ i j, h winner ≤ h i → util (a i) (bundle j) ≤ face j + h i * income j
  income_lt_one : ∀ i, h i * income i < 1
  off_income : ∀ i, i ≠ winner → income i = 0

theorem common_bundle_value (a : A → G → ℝ) (price : G → ℝ) (k : G → ℕ)
    (hcommon : ∀ i z, 0 < k z → a i z = price z) (winner i j : A) :
    util (a i) (commonBundle winner k j) = if j = winner then commonValue price k else 0 := by
  by_cases hj : j = winner
  · subst j
    simp only [commonBundle, ite_true, util, commonValue]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : k z = 0
    · simp [hz]
    · rw [hcommon i z (Nat.pos_of_ne_zero hz)]
  · simp [commonBundle, hj, util]

/-- Award every copy to a specified minimum-payment-price recipient. -/
noncomputable def commonAwardAt (a : A → G → ℝ) (price : G → ℝ) (h : A → ℝ) (k : G → ℕ)
    (winner : A) (hcommon : ∀ i z, 0 < k z → a i z = price z)
    (hprice : ∀ z, 0 ≤ price z) (hh : 0 < h winner) : CommonAward a h k winner := by
  let V := commonValue price k
  have hV : 0 ≤ V := Finset.sum_nonneg fun z _ => mul_nonneg (hprice z) (Nat.cast_nonneg _)
  have hfrac0 : 0 ≤ V - (⌊V⌋ : ℤ) := sub_nonneg.mpr (Int.floor_le V)
  have hfrac1 : V - (⌊V⌋ : ℤ) < 1 := by linarith [Int.lt_floor_add_one V]
  have hpayment : h winner * ((V - (⌊V⌋ : ℤ)) / h winner) = V - (⌊V⌋ : ℤ) := by
    field_simp
  refine {
    bundle := commonBundle winner k
    face := commonFace winner V
    income := commonIncome winner h V
    complete := by intro z; simp [commonBundle]
    bundle_eq := rfl
    face_nonneg := ?_
    income_nonneg := ?_
    owner_value := ?_
    observer_value := ?_
    income_lt_one := ?_
    off_income := by intro i hi; simp [commonIncome, hi]
  }
  · intro i
    dsimp [commonFace]
    split_ifs
    · exact Int.floor_nonneg.mpr hV
    · exact le_rfl
  · intro i
    dsimp [commonIncome]
    split_ifs
    · exact div_nonneg hfrac0 hh.le
    · exact le_rfl
  · intro i
    rw [common_bundle_value a price k hcommon winner i i]
    by_cases hi : i = winner
    · subst i
      simp only [ite_true, commonFace, commonIncome]
      linarith [hpayment]
    · simp [commonFace, commonIncome, hi]
  · intro i j hmin
    rw [common_bundle_value a price k hcommon winner i j]
    by_cases hj : j = winner
    · subst j
      simp only [ite_true, commonFace, commonIncome]
      have hmul := mul_le_mul_of_nonneg_right hmin (div_nonneg hfrac0 hh.le)
      linarith [hpayment]
    · simp [commonFace, commonIncome, hj]
  · intro i
    by_cases hi : i = winner
    · subst i
      simp only [commonIncome, ite_true]
      linarith [hpayment]
    · simp [commonIncome, hi]

theorem CommonAward.observer_bound {a : A → G → ℝ} {h : A → ℝ} {k : G → ℕ} {winner : A}
    (B : CommonAward a h k winner) (hmin : ∀ i, h winner ≤ h i) (i j : A) :
    util (a i) (B.bundle j) ≤ B.face j + h i * B.income j := B.observer_value i j (hmin i)

theorem exists_common_award [Nonempty A] (a : A → G → ℝ) (price : G → ℝ) (h : A → ℝ) (k : G → ℕ)
    (hcommon : ∀ i z, 0 < k z → a i z = price z) (hprice : ∀ z, 0 ≤ price z) (hh : ∀ i, 0 < h i) :
    ∃ winner : A, ∃ B : CommonAward a h k winner,
      (∀ i, h winner ≤ h i) ∧ ∀ i j, util (a i) (B.bundle j) ≤ B.face j + h i * B.income j := by
  obtain ⟨winner, hmin⟩ := Finite.exists_min h
  exact ⟨winner, commonAwardAt a price h k winner hcommon hprice (hh winner), hmin,
    fun i j => (commonAwardAt a price h k winner hcommon hprice (hh winner)).observer_bound hmin i j⟩

/-- An unenvied protected recipient passes all common-good deletions, including value zero. -/
theorem CommonAward.protected_deletion {a : A → G → ℝ} {h : A → ℝ} {k : G → ℕ} {winner : A}
    (B : CommonAward a h k winner) (x : A → G → ℕ)
    (ha : ∀ i z, 0 ≤ a i z) (hprotected : ∀ i, util (a i) (x winner) ≤ util (a i) (x i)) :
    ∀ i j z, 0 < B.bundle j z → util (a i) (x j) - a i z ≤ util (a i) (x i) := by
  intro i j z hz
  have hj : j = winner := by
    by_contra hn
    rw [B.bundle_eq] at hz
    simp [commonBundle, hn] at hz
  subst j
  exact (sub_le_self _ (ha i z)).trans (hprotected i)

noncomputable def chargedCommonStock (price : G → ℝ) (h : ℝ) (k : G → ℕ) : G → ℕ :=
  fun z => if h ≤ price z then k z else 0

noncomputable def deferredCommonStock (price : G → ℝ) (h : ℝ) (k : G → ℕ) : G → ℕ :=
  fun z => if price z < h then k z else 0

theorem common_stock_split (price : G → ℝ) (h : ℝ) (k : G → ℕ) :
    chargedCommonStock price h k + deferredCommonStock price h k = k := by
  ext z
  by_cases hz : h ≤ price z <;> simp [chargedCommonStock, deferredCommonStock, hz, not_lt_of_ge, lt_of_not_ge]

theorem charged_common_stock_le (price : G → ℝ) (h : ℝ) (k : G → ℕ) (z : G) :
    chargedCommonStock price h k z ≤ k z := by
  dsimp [chargedCommonStock]
  split_ifs <;> omega

theorem charged_common_price (price : G → ℝ) (h : ℝ) (k : G → ℕ) (z : G)
    (hz : 0 < chargedCommonStock price h k z) : h ≤ price z := by
  by_contra hn
  simp [chargedCommonStock, hn] at hz

theorem deferred_common_price (price : G → ℝ) (h : ℝ) (k : G → ℕ) (z : G)
    (hz : 0 < deferredCommonStock price h k z) : price z < h := by
  by_contra hn
  simp [deferredCommonStock, hn] at hz

/-- Charged common goods have the ordinary one-payment-unit deletion bound. -/
theorem charged_common_deletion (a : A → G → ℝ) (price : G → ℝ) (h : ℝ) (k : G → ℕ)
    (winner : A) (hh : 0 < h) (hprice : ∀ z, 0 ≤ price z)
    (hcommon : ∀ i z, 0 < k z → a i z = price z) :
    let kc := chargedCommonStock price h k
    let B := commonAwardAt a price (fun _ => h) kc winner
      (fun i z hz => hcommon i z (hz.trans_le (charged_common_stock_le price h k z))) hprice hh
    ∀ i j z, 0 < B.bundle j z →
      util (a i) (B.bundle j) - a i z ≤ B.face j + h * (B.income j - 1) := by
  dsimp only
  intro i j z hz
  have hj : j = winner := by
    by_contra hn
    simp [commonAwardAt, commonBundle, hn] at hz
  subst j
  have hkz : 0 < chargedCommonStock price h k z := by
    simpa [commonAwardAt, commonBundle] using hz
  have hk : 0 < k z := by
    have hle := charged_common_price price h k z hkz
    simpa [chargedCommonStock, hle] using hkz
  have hbound := (commonAwardAt a price (fun _ => h) (chargedCommonStock price h k) winner
    (fun i z hz => hcommon i z (hz.trans_le (charged_common_stock_le price h k z))) hprice hh).observer_value i winner le_rfl
  rw [hcommon i z hk]
  linarith [charged_common_price price h k z hkz]

/-- Physical multiset of an inventory. -/
def inventoryMultiset (k : G → ℕ) : Multiset G := ∑ z, Multiset.replicate (k z) z

@[simp] theorem inventoryMultiset_count (k : G → ℕ) (z : G) : (inventoryMultiset k).count z = k z := by
  simp [inventoryMultiset, Multiset.count_sum', Multiset.count_replicate]

theorem complete_of_multiset_stock (alloc : A → Multiset G) (k : G → ℕ)
    (hstock : (∑ i, alloc i) = inventoryMultiset k) : Complete (fun i z => (alloc i).count z) k := by
  intro z
  have hh := congrArg (Multiset.count z) hstock
  simpa only [Multiset.count_sum', inventoryMultiset_count] using hh

/-- The deferred stock is a complete pool ordered by decreasing common payment price. -/
theorem exists_deferred_common_pool (price : G → ℝ) (h : ℝ) (k : G → ℕ)
    (hh : 0 < h) (hprice : ∀ z, 0 ≤ price z) :
    ∃ pool : List G,
      (pool : Multiset G) = inventoryMultiset (deferredCommonStock price h k) ∧
      (∀ z, pool.count z = deferredCommonStock price h k z) ∧
      pool.Pairwise (fun z z' => price z' / h ≤ price z / h) ∧
      ∀ z ∈ pool, 0 ≤ price z / h ∧ price z / h < 1 := by
  classical
  let stock := inventoryMultiset (deferredCommonStock price h k)
  let order : G → G → Bool := fun z z' => decide (price z' / h ≤ price z / h)
  let pool := stock.toList.mergeSort order
  have hstock : (pool : Multiset G) = stock :=
    (Multiset.coe_eq_coe.mpr (List.mergeSort_perm stock.toList order)).trans (Multiset.coe_toList stock)
  have hcount : ∀ z, pool.count z = deferredCommonStock price h k z := by
    intro z
    have hh := congrArg (Multiset.count z) hstock
    simpa only [Multiset.coe_count, stock, inventoryMultiset_count] using hh
  refine ⟨pool, hstock, hcount, ?_, ?_⟩
  · have htrans : ∀ a b c, order a b = true → order b c = true → order a c = true := by
      intro a b c hab hbc
      apply decide_eq_true
      have hab' : price b / h ≤ price a / h := of_decide_eq_true hab
      have hbc' : price c / h ≤ price b / h := of_decide_eq_true hbc
      exact hbc'.trans hab'
    have htotal : ∀ a b, (order a b || order b a) = true := by
      intro a b
      simp only [order, Bool.or_eq_true, decide_eq_true_eq]
      exact le_total (price b / h) (price a / h)
    have hp := List.pairwise_mergeSort (le := order) htrans htotal stock.toList
    exact hp.imp fun h => of_decide_eq_true h
  · intro z hz
    have hpos : 0 < deferredCommonStock price h k z := by
      rw [← hcount]
      exact List.count_pos_iff.mpr hz
    exact ⟨div_nonneg (hprice z) hh.le, (div_lt_one hh).mpr (deferred_common_price price h k z hpos)⟩


theorem commonAwardAt_total_face (a : A → G → ℝ) (price : G → ℝ) (h : A → ℝ) (k : G → ℕ)
    (winner : A) (hcommon : ∀ i z, 0 < k z → a i z = price z)
    (hprice : ∀ z, 0 ≤ price z) (hh : 0 < h winner) :
    (∑ i, (commonAwardAt a price h k winner hcommon hprice hh).face i) = ⌊commonValue price k⌋ := by
  change (∑ i, if i = winner then ⌊commonValue price k⌋ else (0 : ℤ)) = _
  simp

theorem commonAwardAt_income_exact (a : A → G → ℝ) (price : G → ℝ) (h : A → ℝ) (k : G → ℕ)
    (winner : A) (hcommon : ∀ i z, 0 < k z → a i z = price z)
    (hprice : ∀ z, 0 ≤ price z) (hh : 0 < h winner) :
    (commonAwardAt a price h k winner hcommon hprice hh).income winner =
      (commonValue price k - (⌊commonValue price k⌋ : ℤ)) / h winner := by
  simp [commonAwardAt, commonIncome]

/-- The charged common-price batch fits the same allocation ledger as the ordinary priced batches. -/
noncomputable def chargedCommonPricedAllocation [Nonempty G]
    (a : A → G → ℝ) (price : G → ℝ) (h : ℝ) (k : G → ℕ) (winner : A)
    (hh : 0 < h) (hprice : ∀ z, 0 ≤ price z)
    (hcommon : ∀ i z, 0 < k z → a i z = price z) :
    PricedAllocation a (fun _ => h) (chargedCommonStock price h k) := by
  let hc := fun i z (hz : 0 < chargedCommonStock price h k z) =>
    hcommon i z (hz.trans_le (charged_common_stock_le price h k z))
  let B := commonAwardAt a price (fun _ => h) (chargedCommonStock price h k) winner hc hprice hh
  exact {
    bundle := B.bundle
    face := B.face
    income := B.income
    complete := B.complete
    face_nonneg := B.face_nonneg
    income_nonneg := B.income_nonneg
    owner_value := B.owner_value
    observer_value := fun i j => B.observer_value i j le_rfl
    deletion_value := charged_common_deletion a price h k winner hh hprice hcommon
    income_bound := by
      intro i
      have hn : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
      exact (B.income_lt_one i).le.trans (by linarith)
  }

/-- Feed the complete deferred inventory to the common-pool settlement and recover physical bundles. -/
theorem settle_deferred_common_pool [Nonempty A] {Z : Type*} [Fintype Z]
    (d : A → Z → ℝ) (score : A → ℝ) (error : Z → ℝ)
    (price : G → ℝ) (h : ℝ) (k : G → ℕ)
    (hh : 0 < h) (hprice : ∀ z, 0 ≤ price z)
    (hspan : ∀ i j, score j ≤ score i + 1)
    (herror : ∀ i z, |d i z| ≤ error z) (hE : (∑ z, error z) ≤ 1 / 64) :
    ∃ (trade : A → Z → ℤ) (bundle : A → G → ℕ),
      Complete bundle (deferredCommonStock price h k) ∧
      (∀ z, ∑ i, trade i z = 0) ∧ (∀ i z, |trade i z| ≤ 5) ∧
      (∀ i j,
        (score j + util (fun z => price z / h) (bundle j)) -
          (score i + util (fun z => price z / h) (bundle i)) +
            (∑ z, d i z * ((trade j z : ℝ) - (trade i z : ℝ))) ≤ 1 - deviation d i) ∧
      (∀ i j z, 0 < bundle j z →
        (score j + util (fun z => price z / h) (bundle j)) -
          (score i + util (fun z => price z / h) (bundle i)) +
            (∑ z', d i z' * ((trade j z' : ℝ) - (trade i z' : ℝ))) ≤ price z / h) := by
  obtain ⟨pool, hpool, _, horder, hprices⟩ := exists_deferred_common_pool price h k hh hprice
  obtain ⟨trade, alloc, hstock, hbalance, hbound, hcompare, hdelete⟩ :=
    pool_settlement d score error (fun z => price z / h) pool hspan herror hE
      (fun z hz => ⟨(hprices z hz).1, (hprices z hz).2.le⟩) horder
  refine ⟨trade, fun i z => (alloc i).count z,
    complete_of_multiset_stock alloc _ (hstock.trans hpool), hbalance, hbound, ?_, ?_⟩
  · intro i j
    simpa only [util_count_multiset] using hcompare i j
  · intro i j z hz
    simpa only [util_count_multiset] using hdelete i j z (Multiset.count_pos.mp hz)

end FullSupport
end FairInventories
