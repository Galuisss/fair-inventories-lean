import FairInventories.FullBatch

namespace FairInventories

namespace FullSupport

structure PricedAllocation {A G : Type*} [Fintype A] [Fintype G]
    (a : A → G → ℝ) (h : A → ℝ) (k : G → ℕ) where
  bundle : A → G → ℕ
  face : A → ℤ
  income : A → ℝ
  complete : Complete bundle k
  face_nonneg : ∀ i, 0 ≤ face i
  income_nonneg : ∀ i, 0 ≤ income i
  owner_value : ∀ i, util (a i) (bundle i) = face i + h i * income i
  observer_value : ∀ i j, util (a i) (bundle j) ≤ face j + h i * income j
  deletion_value : ∀ i j z, 0 < bundle j z →
    util (a i) (bundle j) - a i z ≤ face j + h i * (income j - 1)
  income_bound : ∀ i, h i * income i ≤ 2 * Fintype.card G

theorem exists_priced_batches_ledger {A G : Type*} [Fintype A] [Nonempty A] [Fintype G]
    (a : A → G → ℝ) (h : A → ℝ) (k : G → ℕ) (p : G → ℝ)
    (hh : ∀ i, 0 < h i ∧ h i ≤ 1) (hp : ∀ z, 1 ≤ p z)
    (hamax : ∀ i z, a i z ≤ p z) (hmax : ∀ z, ∃ i, a i z = p z) :
    ∃ B : PricedAllocation a h k,
      (∀ i, h i * B.income i ≤ 2 * (Finset.univ.filter (fun z => 0 < k z)).card) ∧
      (∀ i j, util (a i) (B.bundle j) - B.face j ≤ 2 * (Finset.univ.filter (fun z => 0 < k z)).card) := by
  classical
  have hchoice (z : G) : ∃ (w : A) (s : ℝ) (f : ℤ),
      0 ≤ f ∧ 0 ≤ s ∧
      (k z : ℝ) * a w z = f + h w * s ∧ h w * s < 2 ∧
      (∀ i, (k z : ℝ) * a i z ≤ f + h i * s) ∧
      (∀ i, 0 < k z → (k z : ℝ) * a i z - a i z ≤ f + h i * (s - 1)) ∧
      (k z = 0 → s = 0) ∧
      (∀ i, (k z : ℝ) * a i z - f ≤ if 0 < k z then 2 else 0) := by
    by_cases hk : k z = 0
    · refine ⟨Classical.arbitrary A, 0, 0, by norm_num, le_rfl, ?_, ?_, ?_, ?_, (fun _ => rfl), ?_⟩
      · simp [hk]
      · norm_num
      · intro i; simp [hk]
      · intro i hi; omega
      · intro i; simp [hk]
    · have hk1 : 1 ≤ k z := by omega
      obtain ⟨w, s, hs, heq, hres, hprice, hdelete⟩ :=
        batch_pricing (fun i => a i z) h hk1 (hp z) hh (fun i => hamax i z) (hmax z)
      refine ⟨w, s, batchFace (k z) (p z), batch_face_nonneg hk1 (hp z), by linarith,
        heq, ?_, hprice, (fun i _ => hdelete i), (fun hz => (hk hz).elim), ?_⟩
      · linarith
      · intro i
        have hka := mul_le_mul_of_nonneg_left (hamax i z) (Nat.cast_nonneg (k z) : (0 : ℝ) ≤ k z)
        have hb := (batch_face_bounds hk1 (hp z)).2.2
        rw [ite_eq_left (show 0 < k z by omega)]
        linarith
  choose winner s f hf hs hown hres hprice hdelete hzero hfaceResidual using hchoice
  let bundle (i : A) (z : G) : ℕ := if i = winner z then k z else 0
  let face (i : A) : ℤ := ∑ z, if i = winner z then f z else 0
  let income (i : A) : ℝ := ∑ z, if i = winner z then s z else 0
  let valueTerm (i j : A) (z : G) : ℝ := if j = winner z then (k z : ℝ) * a i z else 0
  let priceTerm (i j : A) (z : G) : ℝ := if j = winner z then (f z : ℝ) + h i * s z else 0
  have hvalueSum (i j : A) : util (a i) (bundle j) = ∑ z, valueTerm i j z := by
    apply Finset.sum_congr rfl
    intro z _
    dsimp [bundle, valueTerm]
    split_ifs <;> simp [mul_comm]
  have hpriceSum (i j : A) : (face j : ℝ) + h i * income j = ∑ z, priceTerm i j z := by
    dsimp [face, income]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    dsimp [priceTerm]
    split_ifs <;> simp
  have hterm (i j : A) (z : G) : valueTerm i j z ≤ priceTerm i j z := by
    dsimp [valueTerm, priceTerm]
    split_ifs
    · exact hprice z i
    · exact le_rfl
  have howner (i : A) : util (a i) (bundle i) = face i + h i * income i := by
    rw [hvalueSum, hpriceSum]
    apply Finset.sum_congr rfl
    intro z _
    dsimp [valueTerm, priceTerm]
    split_ifs with hi
    · rw [hi]
      exact hown z
    · rfl
  have hface (i : A) : 0 ≤ face i := by
    exact Finset.sum_nonneg fun z _ => by
      split_ifs
      · exact hf z
      · exact le_rfl
  have hincome (i : A) : 0 ≤ income i := by
    exact Finset.sum_nonneg fun z _ => by
      split_ifs
      · exact hs z
      · exact le_rfl
  have hincomeRefined (i : A) : h i * income i ≤
      2 * (Finset.univ.filter (fun z => 0 < k z)).card := by
    calc
      _ = ∑ z, if i = winner z then h i * s z else 0 := by
        dsimp [income]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        split_ifs <;> simp
      _ ≤ ∑ z : G, if 0 < k z then (2 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro z _
        by_cases hk : 0 < k z
        · simp only [ite_eq_left hk]
          split_ifs with hi
          · rw [hi]; exact (hres z).le
          · norm_num
        · have hz : k z = 0 := by omega
          simp [hk, hzero z hz]
      _ = _ := by rw [← Finset.sum_filter]; simp [mul_comm]
  have hexternal (i j : A) : util (a i) (bundle j) - face j ≤
      2 * (Finset.univ.filter (fun z => 0 < k z)).card := by
    have hfaceSum : (face j : ℝ) = ∑ z, if j = winner z then (f z : ℝ) else 0 := by simp [face]
    rw [hvalueSum, hfaceSum, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ z : G, if 0 < k z then (2 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro z _
        by_cases hj : j = winner z
        · simpa only [valueTerm, ite_eq_left hj] using hfaceResidual z i
        · simp only [valueTerm, ite_eq_right hj, sub_self]
          split_ifs <;> norm_num
      _ = _ := by rw [← Finset.sum_filter]; simp [mul_comm]
  refine ⟨{
    bundle := bundle
    face := face
    income := income
    complete := by intro z; simp [bundle]
    face_nonneg := hface
    income_nonneg := hincome
    owner_value := howner
    observer_value := ?_
    deletion_value := ?_
    income_bound := ?_
  }, hincomeRefined, hexternal⟩
  · intro i j
    rw [hvalueSum, hpriceSum]
    exact Finset.sum_le_sum fun z _ => hterm i j z
  · intro i j z hz
    have hj : j = winner z := by
      by_contra hj
      simp [bundle, hj] at hz
    have hkz : 0 < k z := by simpa only [bundle, hj, reduceIte] using hz
    have hdeletez : valueTerm i j z - a i z ≤ priceTerm i j z - h i := by
      dsimp [valueTerm, priceTerm]
      simp only [hj, reduceIte]
      linarith [hdelete z i hkz]
    have hothers : (∑ w ∈ Finset.univ.erase z, valueTerm i j w) ≤
        ∑ w ∈ Finset.univ.erase z, priceTerm i j w :=
      Finset.sum_le_sum fun w _ => hterm i j w
    have hvalz := Finset.sum_erase_add Finset.univ (valueTerm i j) (Finset.mem_univ z)
    have hpriz := Finset.sum_erase_add Finset.univ (priceTerm i j) (Finset.mem_univ z)
    rw [hvalueSum]
    have hpsum := hpriceSum i j
    linarith
  · intro i
    have hc : (Finset.univ.filter (fun z => 0 < k z)).card ≤ Fintype.card G :=
      Finset.card_filter_le _ _
    exact (hincomeRefined i).trans (by exact_mod_cast Nat.mul_le_mul_left 2 hc)

theorem exists_priced_batches_refined {A G : Type*} [Fintype A] [Nonempty A] [Fintype G]
    (a : A → G → ℝ) (h : A → ℝ) (k : G → ℕ) (p : G → ℝ)
    (hh : ∀ i, 0 < h i ∧ h i ≤ 1) (hp : ∀ z, 1 ≤ p z)
    (hamax : ∀ i z, a i z ≤ p z) (hmax : ∀ z, ∃ i, a i z = p z) :
    ∃ B : PricedAllocation a h k, ∀ i,
      h i * B.income i ≤ 2 * (Finset.univ.filter (fun z => 0 < k z)).card := by
  obtain ⟨B,hB,_⟩ := exists_priced_batches_ledger a h k p hh hp hamax hmax
  exact ⟨B,hB⟩

theorem exists_priced_batches {A G : Type*} [Fintype A] [Nonempty A] [Fintype G]
    (a : A → G → ℝ) (h : A → ℝ) (k : G → ℕ) (p : G → ℝ)
    (hh : ∀ i, 0 < h i ∧ h i ≤ 1) (hp : ∀ z, 1 ≤ p z)
    (hamax : ∀ i z, a i z ≤ p z) (hmax : ∀ z, ∃ i, a i z = p z) :
    Nonempty (PricedAllocation a h k) := by
  obtain ⟨B, _⟩ := exists_priced_batches_refined a h k p hh hp hamax hmax
  exact ⟨B⟩

theorem PricedAllocation.total_face_bound {A G : Type*} [Fintype A] [Fintype G]
    {a : A → G → ℝ} {h : A → ℝ} {k : G → ℕ} (B : PricedAllocation a h k)
    (p : G → ℝ) (hh : ∀ i, 0 ≤ h i) (hmax : ∀ i z, a i z ≤ p z) :
    (∑ i, (B.face i : ℝ)) ≤ ∑ z, p z * k z := by
  calc
    _ ≤ ∑ i, util (a i) (B.bundle i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [B.owner_value]
      exact le_add_of_nonneg_right (mul_nonneg (hh i) (B.income_nonneg i))
    _ ≤ ∑ i, ∑ z, p z * B.bundle i z := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_right (hmax i z) (Nat.cast_nonneg _)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [← Finset.mul_sum]
      congr 1
      exact_mod_cast B.complete z

end FullSupport

end FairInventories
