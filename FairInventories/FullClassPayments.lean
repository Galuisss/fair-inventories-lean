import FairInventories.FullPayment
import FairInventories.FullClasses

namespace FairInventories.FullSupport

theorem same_class_bid_span {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    {a : A → G → ℝ} {S : Finset G} {δ : ℝ} {θ : G → ℝ}
    (hδ : 0 < δ) (_ha : ∀ i z, 0 ≤ a i z) {i j : A}
    (hclass : classOf a S δ θ i = classOf a S δ θ j) {z : G} (hz : z ∈ S) :
    |a i z - a j z| ≤ δ := by
  by_cases hi : a i z = 0
  · have hj := (bidSegment_zero_iff (same_class_segment hclass hz)).mp hi
    simp only [hi, hj, sub_self, abs_zero]
    exact hδ.le
  · exact (same_class_bid_diameter hδ hclass hz hi).le

theorem delta_le_m {t : ℕ} {m : ℝ} (ht : 1 ≤ t) (hm : 0 < m) : delta t m ≤ m := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  unfold delta
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 128 * t)).2
  nlinarith [mul_le_mul_of_nonneg_left ht' hm.le]

theorem exists_class_payments {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (S : Finset G) {t : ℕ} {m : ℝ} (θ : G → ℝ)
    (ht : 1 ≤ t) (hm : 0 < m) (hc : ∀ i, a i c = 1) (ha : ∀ i z, 0 ≤ a i z)
    (hmin : ∀ i z, 0 < a i z → m ≤ a i z) :
    ∃ pay : ProfileClass a S (delta t m) θ → G,
      (∀ C, pay C ∈ insert c S) ∧
      (∀ i, m ≤ a i (pay (classOf a S (delta t m) θ i)) ∧
        a i (pay (classOf a S (delta t m) θ i)) ≤ 1) ∧
      (∀ i j, classOf a S (delta t m) θ i = classOf a S (delta t m) θ j →
        |a i (pay (classOf a S (delta t m) θ i)) - a j (pay (classOf a S (delta t m) θ j))| ≤ delta t m) ∧
      (∀ i z, z ∈ insert c S → 0 < a i z →
        a i (pay (classOf a S (delta t m) θ i)) - 2 * delta t m ≤ a i z) := by
  classical
  let f := classOf a S (delta t m) θ
  have hd := delta_pos ht hm
  have hspan (i j : A) (hij : f i = f j) (z : G) (hz : z ∈ insert c S) : |a i z - a j z| ≤ delta t m := by
    obtain rfl | hz := Finset.mem_insert.mp hz
    · simp [hc, hd.le]
    · exact same_class_bid_span hd ha hij hz
  have hchoice (C : ProfileClass a S (delta t m) θ) :
      ∃ b ∈ insert c S,
        (∀ i : {i : A // f i = C}, m ≤ a i b ∧ a i b ≤ 1) ∧
        (∀ i j : {i : A // f i = C}, |a i b - a j b| ≤ delta t m) ∧
        (∀ (i : {i : A // f i = C}) z, z ∈ insert c S → 0 < a i z → a i b - 2 * delta t m ≤ a i z) := by
    let rep : {i : A // f i = C} := Classical.arbitrary _
    apply exists_payment_type (fun (i : {i : A // f i = C}) z => a i z) rep (insert c S) c
      (Finset.mem_insert_self _ _) (fun i => hc i) (fun i z _ hp => hmin i z hp)
    · intro i z hz
      obtain rfl | hz := Finset.mem_insert.mp hz
      · simp [hc]
      · exact same_class_support (i.property.trans rep.property.symm) hz (ha i z) (ha rep z)
    · intro i j z hz
      exact hspan i j (i.property.trans j.property.symm) z hz
  choose pay hmem hprice hpaySpan hcheap using hchoice
  refine ⟨pay, hmem, ?_, ?_, ?_⟩
  · intro i
    exact hprice (f i) ⟨i, rfl⟩
  · intro i j hij
    have hs := hpaySpan (f i) ⟨i, rfl⟩ ⟨j, hij.symm⟩
    change |a i (pay (f i)) - a j (pay (f j))| ≤ delta t m
    have hij' : f i = f j := hij
    rw [← hij']
    exact hs
  · intro i z hz hp
    exact hcheap (f i) ⟨i, rfl⟩ z hz hp

theorem exists_single_class_payment {A G : Type*} [Fintype A] [Nonempty A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (S : Finset G) {t : ℕ} {m : ℝ} (θ : G → ℝ)
    (ht : 1 ≤ t) (hm : 0 < m) (hc : ∀ i, a i c = 1) (ha : ∀ i z, 0 ≤ a i z)
    (hmin : ∀ i z, 0 < a i z → m ≤ a i z)
    (hone : ∀ i j, classOf a S (delta t m) θ i = classOf a S (delta t m) θ j)
    (hqualify : ∀ z, (¬∀ i j, a i z = a j z) → ∃ i, 1 ≤ a i z) :
    ∃ b ∈ insert c S, (∀ i j, a i b = a j b) ∧
      (∀ i, m ≤ a i b ∧ a i b ≤ 1) ∧
      (∀ i z, z ∈ insert c S → 0 < a i z → a i b - delta t m ≤ a i z) := by
  classical
  let rep : A := Classical.arbitrary _
  have hd := delta_pos ht hm
  obtain ⟨b, hb, hconst, hbprice, hcheap⟩ := exists_constant_payment_type a rep (insert c S) c
    (m := m) (δ := delta t m)
    (Finset.mem_insert_self _ _) hc (fun i z _ hp => hmin i z hp) (by
      intro i j z hz
      obtain rfl | hz := Finset.mem_insert.mp hz
      · simp [hc, hd.le]
      · exact same_class_bid_span hd ha (hone i j) hz) (by
      intro z _ hn
      apply hqualify z
      intro h
      exact hn (fun i => h i rep))
  refine ⟨b, hb, (fun i j => (hconst i).trans (hconst j).symm), ?_, ?_⟩
  · intro i; simpa only [hconst i] using hbprice
  · intro i z hz hp
    simpa only [hconst i] using hcheap i z hz hp

end FairInventories.FullSupport
