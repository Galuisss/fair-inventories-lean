import FairInventories.FullRemainders

namespace FairInventories.FullSupport

variable {A G : Type*} [Fintype A] [Nonempty A] [Fintype G]

private theorem price_release [DecidableEq A] (a h : A → ℝ) (k : ℕ) (hk : k < Fintype.card A) (m δ : ℝ)
    (hm : 0 < m) (hh : ∀ i, m ≤ h i) (hδ : 0 ≤ δ) (ha : ∀ i, 0 ≤ a i)
    (hspan : 0 < k → ∀ i j, |a i-a j| ≤ δ) (hcost : ∀ i j, |h i - h j| ≤ δ) :
    ∃ (S : Finset A) (f : ℤ) (π : ℝ), S.card = k ∧ 0 ≤ f ∧ 0 ≤ π ∧ π ≤ (1+δ)/m ∧
      (∀ i, (f:ℝ) ≤ a i) ∧
      (∀ i j,
        (if j ∈ S then (a i-f)/h i-π else 0) ≤ (if i ∈ S then (a i-f)/h i-π else 0)) ∧
      (∀ i ∈ S, 0 ≤ a i - f - h i*π ∧ a i-f-h i*π ≤ δ*(1+(1+δ)/m) ∧ h i * π ≤ 1+δ) := by
  classical
  by_cases hk0 : k = 0
  · refine ⟨∅,0,0,by simp [hk0],le_rfl,le_rfl,by positivity,by simpa using ha,by simp,by simp⟩
  have span := hspan (Nat.pos_of_ne_zero hk0)
  obtain ⟨f,hf,hr⟩ := residual_floor_prices a ha span
  obtain ⟨S,π,hS,hπ,hnet,hwin⟩ := uniform_price_remainders a h hm hδ hh span hcost
    (fun i => ⟨(hr i).1,(hr i).2.le⟩) hk
  exact ⟨S,f,π,hS,hf,hπ.1,hπ.2,fun i => sub_nonneg.mp (hr i).1,hnet,hwin⟩

/-- Assignment of the valued remainders released by the protected class.
Faces are in coins and the other charges are in the receiving class's payment units. -/
theorem release_purchases (a : A → G → ℝ) (h : A → ℝ) (k : G → ℕ) (m δ P : ℝ)
    (hm : 0 < m) (hh : ∀ i, m ≤ h i) (hδ : 0 ≤ δ) (hP : 0 ≤ P)
    (ha : ∀ i z, 0 ≤ a i z) (haP : ∀ i z, a i z ≤ P) (hk : ∀ z, k z < Fintype.card A)
    (hspan : ∀ z, 0 < k z → ∀ i j, |a i z - a j z| ≤ δ) (hcost : ∀ i j, |h i-h j| ≤ δ) :
    ∃ (B : A → G → ℕ) (face : A → ℤ) (income : A → ℝ),
      Complete B k ∧ (∀ i z, B i z ≤ 1) ∧
      (∀ i, 0 ≤ face i ∧ (face i : ℝ) ≤ Fintype.card G * P) ∧
      (∀ i, 0 ≤ income i ∧ h i * income i ≤ Fintype.card G * (1+δ)) ∧
      (∀ i j, util (a i) (B j) - face j - h i*income j ≤ util (a i) (B i) - face i - h i*income i) ∧
      (∀ i, 0 ≤ util (a i) (B i) - face i - h i * income i ∧
        util (a i) (B i) - face i - h i*income i ≤ Fintype.card G * (δ*(1+(1+δ)/m))) := by
  classical
  choose S f π hS hf hπ hcap hface hp hs using fun z =>
    price_release (fun i => a i z) h (k z) (hk z) m δ hm hh hδ (fun i => ha i z) (hspan z) hcost
  let B (i : A) (z : G) : ℕ := if i ∈ S z then 1 else 0
  let face (i : A) := ∑ z, if i ∈ S z then f z else 0
  let income (i : A) := ∑ z, if i ∈ S z then π z else 0
  let surplus (i j : A) (z : G) := if j ∈ S z then a i z - f z - h i*π z else 0
  have total (i j) : util (a i) (B j) - (face j:ℝ) - h i*income j = ∑ z, surplus i j z := by
    simp only [util,face,income,Int.cast_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro z _; by_cases hz : j ∈ S z <;> simp [surplus,B,hz]
  refine ⟨B,face,income,?_,?_,?_,?_,?_,?_⟩
  · intro z; simp [B,hS]
  · intro i z; by_cases hz : i ∈ S z <;> simp [B,hz]
  · intro i; refine ⟨Finset.sum_nonneg (fun z _ => by split_ifs <;> simp [hf]),?_⟩
    calc
      (face i:ℝ) ≤ ∑ _ : G, P := by
        dsimp only [face]; rw [Int.cast_sum]
        apply Finset.sum_le_sum; intro z _; split_ifs
        · exact (hface z i).trans (haP i z)
        · simpa using hP
      _ = _ := by simp [mul_add]
  · intro i; refine ⟨Finset.sum_nonneg (fun z _ => by split_ifs <;> simp [hπ]),?_⟩
    calc
      h i * income i ≤ ∑ _ : G, (1+δ) := by
        dsimp only [income]; rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro z _; split_ifs with hi
        · exact (hs z i hi).2.2
        · simp; linarith
      _ = _ := by simp [mul_add]
  · intro i j; rw [total,total]; apply Finset.sum_le_sum; intro z _
    have hn := hp z i j
    have pos := hm.trans_le (hh i)
    have eqv (j) : surplus i j z = h i * (if j ∈ S z then (a i z-f z)/h i-π z else 0) := by
      by_cases hj : j ∈ S z <;> simp [surplus,hj,mul_sub,pos.ne'] <;> field_simp
    rw [eqv,eqv]; exact mul_le_mul_of_nonneg_left hn pos.le
  · intro i; rw [total]; refine ⟨Finset.sum_nonneg (fun z _ => ?_),?_⟩
    · by_cases hz : i ∈ S z
      · simpa [surplus,hz] using (hs z i hz).1
      · simp [surplus,hz]
    · calc _ ≤ ∑ _ : G, δ*(1+(1+δ)/m) := by
             apply Finset.sum_le_sum; intro z _; by_cases hz : i ∈ S z
             · simpa [surplus,hz] using (hs z i hz).2.1
             · simp [surplus,hz]; positivity
           _ = _ := by simp

/-- An observer's change in value on a bundle with at most one purchased copy
per column costs at most the sum of the corresponding bid differences. -/
theorem release_external_bound (outside owner : G → ℝ) (B : G → ℕ)
    (face : ℤ) (payment income δ m e : ℝ) (he : 0 ≤ e) (hB : ∀ z, B z ≤ 1)
    (hspan : ∀ z, 0 < B z → outside z - owner z ≤ e)
    (hs : util owner B - face - payment*income ≤ Fintype.card G*(δ*(1+(1+δ)/m))) :
    util outside B - face - payment*income ≤ Fintype.card G*(δ*(1+(1+δ)/m)) + Fintype.card G*e := by
  have hd : util outside B - util owner B ≤ Fintype.card G*e := calc
    _ = ∑ z, (outside z-owner z)*B z := by simp [util,sub_mul,Finset.sum_sub_distrib]
    _ ≤ ∑ _ : G,e := by
      apply Finset.sum_le_sum; intro z _
      by_cases hz : B z = 0
      · simp [hz,he]
      · have h1 : B z = 1 := by have := hB z; omega
        simpa [h1] using hspan z (Nat.pos_of_ne_zero hz)
    _ = _ := by simp
  linarith

/-- The old purchase comparison and the actual deleted item's price certify
deletions after adding the batch, account, and settlement contributions. -/
theorem release_deletion_bound (a : A → G → ℝ) (h : A → ℝ) (B : A → G → ℕ)
    (face : A → ℤ) (income e : A → ℝ)
    (pref : ∀ i j, util (a i) (B j) - face j - h i*income j ≤ util (a i) (B i) - face i - h i*income i)
    (cheap : ∀ i j z, 0 < B j z → h i*(1-e i) ≤ a i z)
    (i j : A) (z : G) (hz : 0 < B j z) :
    util (a i) (B j) - face j - h i*income j - a i z ≤
      util (a i) (B i) - face i - h i*income i - h i*(1-e i) := by linarith [pref i j, cheap i j z hz]

end FairInventories.FullSupport
