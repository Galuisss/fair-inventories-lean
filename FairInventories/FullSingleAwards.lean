import FairInventories.FullCommonAwards

namespace FairInventories.FullSupport

variable {A G : Type*} [Fintype A] [Nonempty A] [Fintype G]
    [DecidableEq A] [DecidableEq G]

/-- The face and payment-unit accounts of actual priced awards. -/
structure ClassAwards (a : A → G → ℝ) (h : A → ℝ) (k : G → ℕ) where
  bundle : A → G → ℕ
  face : A → ℤ
  income : A → ℝ
  complete : Complete bundle k
  face_nonneg : ∀ i,0 ≤ face i
  income_nonneg : ∀ i,0 ≤ income i
  owner_value : ∀ i,util (a i) (bundle i)=face i+h i*income i
  observer_value : ∀ i j,util (a i) (bundle j)≤face j+h i*income j
  deletion_value : ∀ i j z,0<bundle j z →
    util (a i) (bundle j)-a i z≤face j+h i*(income j-1)

noncomputable def PricedAllocation.accounts {a : A → G → ℝ} {h : A → ℝ} {k : G → ℕ}
    (B : PricedAllocation a h k) : ClassAwards a h k :=
  ⟨B.bundle,B.face,B.income,B.complete,B.face_nonneg,B.income_nonneg,
    B.owner_value,B.observer_value,B.deletion_value⟩

noncomputable def ClassAwards.add {a : A → G → ℝ} {h : A → ℝ} {k l : G → ℕ}
    (B : ClassAwards a h k) (C : ClassAwards a h l) : ClassAwards a h (k+l) := by
  refine {
    bundle := fun i => B.bundle i+C.bundle i
    face := B.face+C.face
    income := B.income+C.income
    complete := by intro z; simp only [Pi.add_apply,Finset.sum_add_distrib]; rw [B.complete z,C.complete z]
    face_nonneg := fun i => add_nonneg (B.face_nonneg i) (C.face_nonneg i)
    income_nonneg := fun i => add_nonneg (B.income_nonneg i) (C.income_nonneg i)
    owner_value := ?_
    observer_value := ?_
    deletion_value := ?_
  }
  · intro i; simp only [util_add,Pi.add_apply,Int.cast_add,B.owner_value,C.owner_value]; ring
  · intro i j
    simp only [util_add,Pi.add_apply,Int.cast_add]
    linarith [B.observer_value i j,C.observer_value i j]
  · intro i j z hz
    simp only [Pi.add_apply] at hz
    simp only [util_add,Pi.add_apply,Int.cast_add]
    rcases Nat.add_pos_iff_pos_or_pos.mp hz with hB|hC
    · linarith [B.deletion_value i j z hB,C.observer_value i j]
    · linarith [C.deletion_value i j z hC,B.observer_value i j]

/-- Columns with no awarded stock do not constrain batch pricing. -/
theorem exists_priced_batches_on (a : A → G → ℝ) (h : A → ℝ) (k : G → ℕ)
    (p : G → ℝ) (hh : ∀ i,0<h i ∧ h i≤1)
    (hp : ∀ z,0<k z → 1≤p z) (hmax : ∀ z,∃i,a i z=p z)
    (hamax : ∀ i z,a i z≤p z) : Nonempty (PricedAllocation a h k) := by
  classical
  let a' (i : A) (z : G) := if 1≤p z then a i z else 1
  let p' (z : G) := if 1≤p z then p z else 1
  obtain ⟨B⟩ := exists_priced_batches a' h k p' hh (by intro z; dsimp [p']; split_ifs <;> linarith)
    (by intro i z; dsimp [a',p']; split_ifs <;> simp [hamax])
    (by intro z; by_cases hz : 1≤p z
        · obtain ⟨i,hi⟩ := hmax z; exact ⟨i,by simp [a',p',hz,hi]⟩
        · exact ⟨Classical.arbitrary A,by simp [a',p',hz]⟩)
  have stock (j : A) (z : G) : B.bundle j z≤k z :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq (B.complete z)
  have same (i j : A) : util (a i) (B.bundle j)=util (a' i) (B.bundle j) := by
    apply Finset.sum_congr rfl; intro z _
    by_cases hz : B.bundle j z=0
    · simp [hz]
    · simp [a',hp z ((Nat.pos_of_ne_zero hz).trans_le (stock j z))]
  refine ⟨{
    bundle := B.bundle
    face := B.face
    income := B.income
    complete := B.complete
    face_nonneg := B.face_nonneg
    income_nonneg := B.income_nonneg
    owner_value := by intro i; rw [same]; exact B.owner_value i
    observer_value := by intro i j; rw [same]; exact B.observer_value i j
    deletion_value := ?_
    income_bound := B.income_bound
  }⟩
  intro i j z hz
  rw [same]
  have heq : a' i z=a i z := by simp [a',hp z (hz.trans_le (stock j z))]
  simpa only [heq] using B.deletion_value i j z hz

noncomputable def highAwardStock (p : G → ℝ) (k : G → ℕ) : G → ℕ :=
  fun z => if 1≤p z then k z else 0

noncomputable def commonAwardStock (p : G → ℝ) (k : G → ℕ) : G → ℕ :=
  fun z => if p z<1 then k z else 0

theorem award_stock_split (p : G → ℝ) (k : G → ℕ) :
    highAwardStock p k+commonAwardStock p k=k := by
  ext z; by_cases hz : 1≤p z <;> simp [highAwardStock,commonAwardStock,hz,not_lt_of_ge,lt_of_not_ge]

/-- One-class residual stock splits into priced awards and the entire common
pool below the payment price. -/
theorem exists_single_class_awards [Nonempty G] (a : A → G → ℝ) (p : G → ℝ)
    (k : G → ℕ) (h : ℝ) (hh : 0<h ∧ h≤1)
    (hp : ∀ z,0≤p z) (hamax : ∀ i z,a i z≤p z) (hmax : ∀ z,∃i,a i z=p z)
    (hqualify : ∀ z,(¬∀i j,a i z=a j z)→∃i,1≤a i z) :
    ∃ (F poolStock : G → ℕ) (B : ClassAwards a (fun _ => h) F),
      F+deferredCommonStock p h poolStock=k ∧
      (∀z,poolStock z≤k z) ∧
      (∀i z,0<poolStock z→a i z=p z) ∧
      (∀i,h*B.income i≤3*Fintype.card G) := by
  classical
  let high := highAwardStock p k
  let common := commonAwardStock p k
  have hcommon (i : A) (z : G) (hz : 0<common z) : a i z=p z := by
    have hzlow : p z<1 := by by_contra hn; simp [common,commonAwardStock,hn] at hz
    have heq : ∀i j,a i z=a j z := by
      by_contra hne
      obtain ⟨j,hj⟩ := hqualify z hne
      linarith [hamax j z]
    obtain ⟨j,hj⟩ := hmax z
    exact (heq i j).trans hj
  obtain ⟨B⟩ := exists_priced_batches_on a (fun _ => h) high p (fun _ => hh)
    (by intro z hz; by_contra hn; simp [high,highAwardStock,hn] at hz) hmax hamax
  let winner : A := Classical.arbitrary A
  let C := chargedCommonPricedAllocation a p h common winner hh.1 hp hcommon
  let D := B.accounts.add C.accounts
  refine ⟨high+chargedCommonStock p h common,common,D,?_,?_,hcommon,?_⟩
  · rw [add_assoc,common_stock_split]; exact award_stock_split p k
  · intro z; dsimp [common,commonAwardStock]; split_ifs <;> omega
  · intro i
    have hc : h*C.income i<1 := by
      exact (commonAwardAt a p (fun _ : A => h) (chargedCommonStock p h common) winner
        (fun i z hz => hcommon i z (hz.trans_le (charged_common_stock_le p h common z))) hp hh.1).income_lt_one i
    have hn : (1:ℝ)≤Fintype.card G := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card G)
    change h*(B.income i+C.income i)≤_
    linarith [B.income_bound i]

end FairInventories.FullSupport
