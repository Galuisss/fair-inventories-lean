import FairInventories.FullSingleAwards

namespace FairInventories.FullSupport

variable {A G : Type*} [Fintype A] [Nonempty A] [Fintype G] [DecidableEq A] [DecidableEq G]

theorem exists_priced_batches_ledger_on (a : A → G → ℝ) (h : A → ℝ) (k : G → ℕ)
    (p : G → ℝ) (hh : ∀ i, 0 < h i ∧ h i ≤ 1)
    (hp : ∀ z, 0 < k z → 1 ≤ p z) (hmax : ∀ z, ∃ i, a i z = p z)
    (hamax : ∀ i z, a i z ≤ p z) :
    ∃ B : PricedAllocation a h k,
      (∀ i, h i * B.income i ≤ 2 * (Finset.univ.filter (fun z => 0 < k z)).card) ∧
      (∀ i j, util (a i) (B.bundle j) - B.face j ≤ 2 * (Finset.univ.filter (fun z => 0 < k z)).card) := by
  classical
  let a' (i : A) (z : G) := if 1 ≤ p z then a i z else 1
  let p' (z : G) := if 1 ≤ p z then p z else 1
  obtain ⟨B,hB,hE⟩ := exists_priced_batches_ledger a' h k p' hh
    (by intro z; dsimp [p']; split_ifs <;> linarith)
    (by intro i z; dsimp [a',p']; split_ifs <;> simp [hamax])
    (by intro z; by_cases hz : 1 ≤ p z
        · obtain ⟨i,hi⟩ := hmax z; exact ⟨i,by simp [a',p',hz,hi]⟩
        · exact ⟨Classical.arbitrary A,by simp [a',p',hz]⟩)
  have stock (j : A) (z : G) : B.bundle j z ≤ k z :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq (B.complete z)
  have same (i j : A) : util (a i) (B.bundle j) = util (a' i) (B.bundle j) := by
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : B.bundle j z = 0
    · simp [hz]
    · simp [a',hp z ((Nat.pos_of_ne_zero hz).trans_le (stock j z))]
  refine ⟨{
    bundle := B.bundle, face := B.face, income := B.income, complete := B.complete
    face_nonneg := B.face_nonneg, income_nonneg := B.income_nonneg
    owner_value := by intro i; rw [same]; exact B.owner_value i
    observer_value := by intro i j; rw [same]; exact B.observer_value i j
    deletion_value := ?_, income_bound := B.income_bound
  }, hB, ?_⟩
  · intro i j z hz
    rw [same]
    have heq : a' i z = a i z := by simp [a',hp z (hz.trans_le (stock j z))]
    simpa only [heq] using B.deletion_value i j z hz
  · intro i j
    simpa only [same] using hE i j

structure MultiAwards (a : A → G → ℝ) (h : A → ℝ) (k : G → ℕ) (p : G → ℝ) (winner : A) where
  batch : PricedAllocation a h (highAwardStock p k)
  common : CommonAward a h (commonAwardStock p k) winner
  common_prices : ∀ i z, 0 < commonAwardStock p k z → a i z = p z
  batch_income : ∀ i, h i * batch.income i ≤ 2 * (Finset.univ.filter (fun z => 0 < highAwardStock p k z)).card
  batch_external : ∀ i j, util (a i) (batch.bundle j) - batch.face j ≤
    2 * (Finset.univ.filter (fun z => 0 < highAwardStock p k z)).card

noncomputable def MultiAwards.bundle {a : A → G → ℝ} {h : A → ℝ} {k : G → ℕ} {p : G → ℝ} {w : A}
    (B : MultiAwards a h k p w) (i : A) : G → ℕ := B.batch.bundle i + B.common.bundle i

noncomputable def MultiAwards.face {a : A → G → ℝ} {h : A → ℝ} {k : G → ℕ} {p : G → ℝ} {w : A}
    (B : MultiAwards a h k p w) : A → ℤ := B.batch.face + B.common.face

noncomputable def MultiAwards.income {a : A → G → ℝ} {h : A → ℝ} {k : G → ℕ} {p : G → ℝ} {w : A}
    (B : MultiAwards a h k p w) : A → ℝ := B.batch.income + B.common.income

theorem exists_multi_awards (a : A → G → ℝ) (h : A → ℝ) (k : G → ℕ) (p : G → ℝ) (winner : A)
    (hh : ∀ i, 0 < h i ∧ h i ≤ 1) (hp : ∀ z, 0 ≤ p z)
    (hamax : ∀ i z, a i z ≤ p z) (hmax : ∀ z, ∃ i, a i z = p z)
    (hqualify : ∀ z, (¬∀ i j, a i z = a j z) → ∃ i, 1 ≤ a i z) :
    Nonempty (MultiAwards a h k p winner) := by
  classical
  let high := highAwardStock p k
  let common := commonAwardStock p k
  have hcommon (i : A) (z : G) (hz : 0 < common z) : a i z = p z := by
    have hzlow : p z < 1 := by by_contra hn; simp [common,commonAwardStock,hn] at hz
    have heq : ∀ i j, a i z = a j z := by
      by_contra hn
      obtain ⟨j,hj⟩ := hqualify z hn
      linarith [hamax j z]
    obtain ⟨j,hj⟩ := hmax z
    exact (heq i j).trans hj
  obtain ⟨batch,hbatch,hbatchExternal⟩ := exists_priced_batches_ledger_on a h high p hh
    (by intro z hz; by_contra hn; simp [high,highAwardStock,hn] at hz) hmax hamax
  exact ⟨⟨batch, commonAwardAt a p h common winner hcommon hp (hh winner).1,
    hcommon, hbatch, hbatchExternal⟩⟩

theorem MultiAwards.complete {a : A → G → ℝ} {h : A → ℝ} {k : G → ℕ} {p : G → ℝ} {w : A}
    (B : MultiAwards a h k p w) : Complete B.bundle k := by
  intro z
  simp only [MultiAwards.bundle, Pi.add_apply, Finset.sum_add_distrib]
  rw [B.batch.complete, B.common.complete]
  exact congrFun (award_stock_split p k) z

theorem MultiAwards.owner_value {a : A → G → ℝ} {h : A → ℝ} {k : G → ℕ} {p : G → ℝ} {w : A}
    (B : MultiAwards a h k p w) (i : A) : util (a i) (B.bundle i) = B.face i + h i * B.income i := by
  simp only [MultiAwards.bundle, MultiAwards.face, MultiAwards.income, util_add, Pi.add_apply, Int.cast_add]
  rw [B.batch.owner_value, B.common.owner_value]
  ring

theorem MultiAwards.common_external_exact {a : A → G → ℝ} {h : A → ℝ} {k : G → ℕ} {p : G → ℝ} {w : A}
    (B : MultiAwards a h k p w) (i j : A) : util (a i) (B.common.bundle j) = B.common.face j + h j * B.common.income j := by
  have hv : util (a i) (B.common.bundle j) = util (a j) (B.common.bundle j) := by
    rw [B.common.bundle_eq, common_bundle_value a p _ B.common_prices w i j,
      common_bundle_value a p _ B.common_prices w j j]
  rw [hv, B.common.owner_value]

theorem MultiAwards.class_observer {C : Type*} {a : A → G → ℝ} {h : A → ℝ} {k : G → ℕ} {p : G → ℝ} {w : A}
    (B : MultiAwards a h k p w) (f : A → C) (hmin : ∀ i, f i = f w → h w ≤ h i)
    (i j : A) (hij : f i = f j) : util (a i) (B.bundle j) ≤ B.face j + h i * B.income j := by
  have hc : util (a i) (B.common.bundle j) ≤ B.common.face j + h i * B.common.income j := by
    by_cases hj : j = w
    · subst j; exact B.common.observer_value i w (hmin i hij)
    · have hzero : B.common.bundle j = 0 := by
        rw [B.common.bundle_eq]
        funext z
        simp [commonBundle, hj]
      rw [hzero, util_zero, B.common.off_income j hj, mul_zero, add_zero]
      exact_mod_cast B.common.face_nonneg j
  simp only [MultiAwards.bundle, MultiAwards.face, MultiAwards.income, util_add, Pi.add_apply, Int.cast_add]
  linarith [B.batch.observer_value i j]

theorem MultiAwards.external_payment_bound {a : A → G → ℝ} {h : A → ℝ} {k : G → ℕ} {p : G → ℝ} {w : A}
    (B : MultiAwards a h k p w) (i j : A) :
    util (a i) (B.bundle j) - B.face j - h j * B.income j ≤ |h i - h j| * B.batch.income j := by
  have hc := B.common_external_exact i j
  have hb := B.batch.observer_value i j
  have ha := mul_le_mul_of_nonneg_right (le_abs_self (h i - h j)) (B.batch.income_nonneg j)
  simp only [MultiAwards.bundle, MultiAwards.face, MultiAwards.income, util_add, Pi.add_apply, Int.cast_add]
  nlinarith

theorem MultiAwards.external_face_bound {a : A → G → ℝ} {h : A → ℝ} {k : G → ℕ} {p : G → ℝ} {w : A}
    (B : MultiAwards a h k p w) (i j : A) :
    util (a i) (B.bundle j) - B.face j ≤
      2 * (Finset.univ.filter (fun z => 0 < highAwardStock p k z)).card + 1 := by
  have hc := B.common_external_exact i j
  have hi := B.common.income_lt_one j
  have hb := B.batch_external i j
  simp only [MultiAwards.bundle, MultiAwards.face, util_add, Pi.add_apply, Int.cast_add]
  linarith

end FairInventories.FullSupport
