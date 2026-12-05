import FairInventories.FullReleasePurchases
import FairInventories.MixedResource

namespace FairInventories.FullSupport

variable {A C G : Type*} [Fintype A] [Fintype C] [Fintype G]
    [DecidableEq A] [DecidableEq C] [DecidableEq G]

structure GlobalRelease (a : A → G → ℝ) (h : A → ℝ) (f : A → C) (receiver : C)
    (c : G) (S : Finset G) (N₀ : ℕ) (m δ P : ℝ) where
  released : G → ℕ
  valued : G → ℕ
  ignored : G → ℕ
  purchases : A → G → ℕ
  face : A → ℤ
  income : A → ℝ
  small : ∀ z, released z < N₀
  split : ∀ z, valued z + ignored z = released z
  support : ∀ z, 0 < released z → z ∈ insert c S
  valued_positive : ∀ i, f i = receiver → ∀ z, 0 < valued z → 0 < a i z
  ignored_support : ∀ z, 0 < ignored z → z ∈ S
  ignored_zero : ∀ i, f i = receiver → ∀ z, 0 < ignored z → a i z = 0
  complete : Complete purchases valued
  one_copy : ∀ i z, purchases i z ≤ 1
  off_class : ∀ i, f i ≠ receiver → purchases i = 0 ∧ face i = 0 ∧ income i = 0
  face_bound : ∀ i, 0 ≤ face i ∧ (face i : ℝ) ≤ Fintype.card G * P
  income_bound : ∀ i, 0 ≤ income i ∧ h i * income i ≤ Fintype.card G * (1 + δ)
  preferences : ∀ i j, f i = receiver → f j = receiver →
    util (a i) (purchases j) - face j - h i * income j ≤
      util (a i) (purchases i) - face i - h i * income i
  surplus : ∀ i, f i = receiver →
    0 ≤ util (a i) (purchases i) - face i - h i * income i ∧
      util (a i) (purchases i) - face i - h i * income i ≤
        Fintype.card G * (δ * (1 + (1 + δ) / m))

theorem exists_global_release (a : A → G → ℝ) (h : A → ℝ) (f : A → C)
    (onto : Function.Surjective f) (sourceClass receiver : C) (c b₀ : G)
    (S Z : Finset G) (r : G → ℤ) (tail : ℤ) (m δ P : ℝ)
    (hsize : Fintype.card {i : A // f i = sourceClass} ≤ Fintype.card {i : A // f i = receiver})
    (hb : b₀ ∈ insert c S) (hZ : Z ⊆ S) (hbZ : b₀ ∉ Z)
    (hr : ∀ z, 0 ≤ r z ∧ r z < Fintype.card {i : A // f i = sourceClass})
    (hrout : ∀ z ∉ Z, r z = 0)
    (htail : 0 ≤ tail ∧ tail < Fintype.card {i : A // f i = sourceClass})
    (hm : 0 < m) (hh : ∀ i, f i = receiver → m ≤ h i)
    (hδ : 0 ≤ δ) (hP : 0 ≤ P)
    (ha : ∀ i z, 0 ≤ a i z) (haP : ∀ i z, a i z ≤ P)
    (hc : ∀ i, a i c = 1)
    (hsupport : ∀ i j, f i = receiver → f j = receiver → ∀ z ∈ S,
      (0 < a i z ↔ 0 < a j z))
    (hspan : ∀ i j, f i = receiver → f j = receiver → ∀ z ∈ S,
      |a i z - a j z| ≤ δ)
    (hcost : ∀ i j, f i = receiver → f j = receiver → |h i - h j| ≤ δ) :
    ∃ R : GlobalRelease a h f receiver c S (Fintype.card {i : A // f i = sourceClass}) m δ P,
      ∀ z, R.released z = (r z).toNat + if z = b₀ then tail.toNat else 0 := by
  classical
  let B := {i : A // f i = receiver}
  obtain ⟨j₀, hj₀⟩ := onto receiver
  letI : Nonempty B := ⟨⟨j₀, hj₀⟩⟩
  let released (z : G) : ℕ := (r z).toNat + if z = b₀ then tail.toNat else 0
  let valued (z : G) : ℕ := if 0 < a j₀ z then released z else 0
  let ignored (z : G) : ℕ := if 0 < a j₀ z then 0 else released z
  have small (z : G) : released z < Fintype.card {i : A // f i = sourceClass} := by
    by_cases hz : z = b₀
    · subst z
      have hr0 := hrout b₀ hbZ
      simp only [released, hr0, Int.toNat_zero, ite_true, zero_add]
      omega
    · simp only [released, ite_eq_right hz, add_zero]
      have hz' := hr z
      omega
  have support (z : G) (hz : 0 < released z) : z ∈ insert c S := by
    by_cases hzb : z = b₀
    · simpa only [hzb] using hb
    · have hzpos : 0 < (r z).toNat := by simpa [released, hzb] using hz
      have hzZ : z ∈ Z := by
        by_contra hn
        rw [hrout z hn] at hzpos
        simp at hzpos
      exact Finset.mem_insert_of_mem (hZ hzZ)
  have split (z : G) : valued z + ignored z = released z := by
    dsimp [valued, ignored]
    split_ifs <;> omega
  have vpos (i : A) (hi : f i = receiver) (z : G) (hz : 0 < valued z) : 0 < a i z := by
    have hp : 0 < a j₀ z := by by_contra hn; simp [valued, hn] at hz
    have hrz : 0 < released z := by simpa [valued, hp] using hz
    rcases Finset.mem_insert.mp (support z hrz) with hzc | hzS
    · simpa [hzc, hc]
    · exact (hsupport j₀ i hj₀ hi z hzS).mp hp
  have izero (i : A) (hi : f i = receiver) (z : G) (hz : 0 < ignored z) :
      z ∈ S ∧ a i z = 0 := by
    have hn : ¬0 < a j₀ z := by intro hp; simp [ignored, hp] at hz
    have hrz : 0 < released z := by simpa [ignored, hn] using hz
    have hzS : z ∈ S := by
      rcases Finset.mem_insert.mp (support z hrz) with hzc | hzS
      · have : 0 < a j₀ z := by simp [hzc, hc]
        exact (hn this).elim
      · exact hzS
    refine ⟨hzS, le_antisymm (not_lt.mp ?_) (ha i z)⟩
    exact fun hp => hn ((hsupport j₀ i hj₀ hi z hzS).mpr hp)
  obtain ⟨purchasesB, faceB, incomeB, hcomplete, hone, hface, hincome, hpref, hsurplus⟩ :=
    release_purchases (fun i : B => a i.val) (fun i : B => h i.val) valued m δ P
      hm (fun i => hh i.val i.property) hδ hP (fun i => ha i.val) (fun i => haP i.val)
      (fun z => (Nat.le_add_right (valued z) (ignored z)).trans_eq (split z) |>.trans_lt ((small z).trans_le hsize))
      (fun z hz i j => by
        have hrz : 0 < released z := lt_of_lt_of_le hz (by rw [← split]; omega)
        rcases Finset.mem_insert.mp (support z hrz) with hzc | hzS
        · simp [hzc, hc, hδ]
        · exact hspan i.val j.val i.property j.property z hzS)
      (fun i j => hcost i.val j.val i.property j.property)
  let purchases (i : A) : G → ℕ := if hi : f i = receiver then purchasesB ⟨i, hi⟩ else 0
  let face (i : A) : ℤ := if hi : f i = receiver then faceB ⟨i, hi⟩ else 0
  let income (i : A) : ℝ := if hi : f i = receiver then incomeB ⟨i, hi⟩ else 0
  have onP (i : B) : purchases i.val = purchasesB i := by simp [purchases, i.property]
  have onF (i : B) : face i.val = faceB i := by simp [face, i.property]
  have onI (i : B) : income i.val = incomeB i := by simp [income, i.property]
  refine ⟨{
    released := released, valued := valued, ignored := ignored
    purchases := purchases, face := face, income := income
    small := small, split := split, support := support, valued_positive := vpos
    ignored_support := fun z hz => (izero j₀ hj₀ z hz).1
    ignored_zero := fun i hi z hz => (izero i hi z hz).2
    complete := ?_, one_copy := ?_, off_class := ?_
    face_bound := ?_, income_bound := ?_, preferences := ?_, surplus := ?_
  }, fun _ => rfl⟩
  · intro z
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => f i = receiver) (fun i => purchases i z)]
    have hpz : (∑ i : B, purchases i.val z) = ∑ i : B, purchasesB i z := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrFun (onP i) z
    rw [hpz]
    have hz : (∑ i : {i : A // ¬f i = receiver}, purchases i.val z) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [purchases, i.property]
    rw [hz, add_zero]
    exact hcomplete z
  · intro i z
    by_cases hi : f i = receiver
    · simpa [purchases, hi] using hone ⟨i, hi⟩ z
    · simp [purchases, hi]
  · intro i hi
    simp [purchases, face, income, hi]
  · intro i
    by_cases hi : f i = receiver
    · simpa [face, hi] using hface ⟨i, hi⟩
    · simp [face, hi, mul_nonneg (Nat.cast_nonneg (Fintype.card G) : (0 : ℝ) ≤ _) hP]
  · intro i
    by_cases hi : f i = receiver
    · simpa [income, hi] using hincome ⟨i, hi⟩
    · simp [income, hi, mul_nonneg (Nat.cast_nonneg (Fintype.card G) : (0 : ℝ) ≤ _)
        (show 0 ≤ 1 + δ by linarith)]
  · intro i j hi hj
    simpa [purchases, face, income, hi, hj] using hpref ⟨i, hi⟩ ⟨j, hj⟩
  · intro i hi
    simpa [purchases, face, income, hi] using hsurplus ⟨i, hi⟩

theorem GlobalRelease.purchase_positive {a : A → G → ℝ} {h : A → ℝ} {f : A → C}
    {receiver : C} {c : G} {S : Finset G} {N₀ : ℕ} {m δ P : ℝ}
    (R : GlobalRelease a h f receiver c S N₀ m δ P)
    (i j : A) (hi : f i = receiver) (z : G) (hz : 0 < R.purchases j z) :
    z ∈ insert c S ∧ 0 < a i z := by
  have hval : 0 < R.valued z := hz.trans_le ((allocated_single_le R.purchases j z).trans_eq (R.complete z))
  have hrel : 0 < R.released z := by rw [← R.split]; omega
  exact ⟨R.support z hrel, R.valued_positive i hi z hval⟩

theorem GlobalRelease.ignored_small {a : A → G → ℝ} {h : A → ℝ} {f : A → C}
    {receiver : C} {c : G} {S : Finset G} {N₀ : ℕ} {m δ P : ℝ}
    (R : GlobalRelease a h f receiver c S N₀ m δ P) (z : G) : R.ignored z < N₀ := by
  have hs := R.split z
  have hb := R.small z
  omega

theorem GlobalRelease.priced_deletion {a : A → G → ℝ} {h : A → ℝ} {f : A → C}
    {receiver : C} {c : G} {S : Finset G} {N₀ : ℕ} {m δ P : ℝ}
    (R : GlobalRelease a h f receiver c S N₀ m δ P) (e : A → ℝ)
    (cheap : ∀ i, f i = receiver → ∀ z ∈ insert c S, 0 < a i z → h i * (1 - e i) ≤ a i z)
    (i j : A) (hi : f i = receiver) (hj : f j = receiver) (z : G)
    (hz : 0 < R.purchases j z) :
    util (a i) (R.purchases j) - R.face j - h i * R.income j - a i z ≤
      util (a i) (R.purchases i) - R.face i - h i * R.income i - h i * (1 - e i) := by
  have hp := R.purchase_positive i j hi z hz
  linarith [R.preferences i j hi hj, cheap i hi z hp.1 hp.2]

theorem released_toNat_cast (r : G → ℤ) (tail : ℤ) (b₀ z : G)
    (hr : 0 ≤ r z) (ht : 0 ≤ tail) :
    (((r z).toNat + if z = b₀ then tail.toNat else 0 : ℕ) : ℤ) =
      r z + if z = b₀ then tail else 0 := by
  split_ifs <;> omega

end FairInventories.FullSupport
