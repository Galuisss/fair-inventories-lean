import FairInventories.FullColumnBudget

namespace FairInventories.FullSupport

noncomputable def leastPositiveOrOne {A : Type*} [Fintype A] (a : A → ℝ) : ℝ :=
  if h : (positiveBids a).Nonempty then (positiveBids a).min' h else 1

theorem leastPositiveOrOne_pos {A : Type*} [Fintype A] (a : A → ℝ) : 0 < leastPositiveOrOne a := by
  classical
  unfold leastPositiveOrOne
  split_ifs with h
  · exact (Finset.mem_filter.mp ((positiveBids a).min'_mem h)).2
  · norm_num

theorem leastPositiveOrOne_le {A : Type*} [Fintype A] (a : A → ℝ) (i : A) (hi : 0 < a i) :
    leastPositiveOrOne a ≤ a i := by
  classical
  have hmem : a i ∈ positiveBids a := Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi⟩
  have h : (positiveBids a).Nonempty := ⟨a i, hmem⟩
  simp only [leastPositiveOrOne, dite_eq_left h]
  exact (positiveBids a).min'_le _ hmem

theorem leastPositiveOrOne_ge {A : Type*} [Fintype A] (a : A → ℝ) {m : ℝ}
    (hm1 : m ≤ 1) (hmin : ∀ i, 0 < a i → m ≤ a i) : m ≤ leastPositiveOrOne a := by
  classical
  unfold leastPositiveOrOne
  split_ifs with h
  · have hm := (positiveBids a).min'_mem h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hm).1
    have hp := (Finset.mem_filter.mp hm).2
    rw [← hi]
    exact hmin i (by simpa only [hi] using hp)
  · exact hm1

theorem exists_profile_banks {A G : Type*} [Fintype A] [Nonempty A] [Fintype G]
    (a : A → G → ℝ) {t : ℕ} {m P : ℝ}
    (ht : 1 ≤ t) (hm : 0 < m) (hm1 : m ≤ 1) (hP : 1 ≤ P)
    (ha : ∀ i z, 0 ≤ a i z) (hmax : ∀ i z, a i z ≤ P)
    (hmin : ∀ i z, 0 < a i z → m ≤ a i z) :
    ∃ (θ u : G → ℝ) (R K : G → ℕ),
      (∀ z, 0 < u z ∧ m ≤ u z) ∧
      (∀ i z, a i z ≠ 0 → u z ≤ a i z) ∧
      (∀ z, (R z : ℝ) ≤ 13000 * (Fintype.card A : ℝ)^2 * t / m ∧
        (K z : ℝ) ≤ 13000 * (Fintype.card A : ℝ)^2 * t * P / m) ∧
      (∀ z, (∃ i, 0 < a i z) → (∃ i, a i z < 1) →
        R z = columnCopies (fun i => a i z) t m (θ z) (u z) ∧
        K z = columnCoins (fun i => a i z) t m (θ z)) ∧
      (∀ z, (∀ i, 1 ≤ a i z) → R z = Fintype.card A ∧ K z = 0) ∧
      (∀ z, (∀ i, a i z = 0) → R z = 0 ∧ K z = 0) := by
  classical
  let u (z : G) := leastPositiveOrOne (fun i => a i z)
  have hu (z : G) : 0 < u z ∧ m ≤ u z :=
    ⟨leastPositiveOrOne_pos _, leastPositiveOrOne_ge _ hm1 (fun i => hmin i z)⟩
  choose θ hθ0 hθδ hR hK using fun z => exists_column_budget (fun i => a i z)
    ht hm hm1 hP (hu z).2 (fun i => hmax i z)
  let R (z : G) : ℕ := if ∀ i, 1 ≤ a i z then Fintype.card A else
    if ∀ i, a i z = 0 then 0 else columnCopies (fun i => a i z) t m (θ z) (u z)
  let K (z : G) : ℕ := if (∀ i, 1 ≤ a i z) ∨ (∀ i, a i z = 0) then 0 else
    columnCoins (fun i => a i z) t m (θ z)
  have hn : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hsmall : (Fintype.card A : ℝ) ≤ 13000 * (Fintype.card A : ℝ)^2 * t / m := by
    apply (le_div_iff₀ hm).2
    have hnm := mul_le_mul_of_nonneg_left hm1 (Nat.cast_nonneg (Fintype.card A) :
      (0 : ℝ) ≤ Fintype.card A)
    have hn2 : (Fintype.card A : ℝ) ≤ (Fintype.card A : ℝ)^2 := by nlinarith
    have hnt := mul_le_mul_of_nonneg_left htR (sq_nonneg (Fintype.card A : ℝ))
    nlinarith
  refine ⟨θ, u, R, K, hu, ?_, ?_, ?_, ?_, ?_⟩
  · intro i z hnz
    exact leastPositiveOrOne_le _ i (lt_of_le_of_ne (ha i z) (Ne.symm hnz))
  · intro z
    constructor
    · by_cases hhigh : ∀ i, 1 ≤ a i z
      · simpa only [R, ite_eq_left hhigh] using hsmall
      · by_cases hzero : ∀ i, a i z = 0
        · simp only [R, ite_eq_right hhigh, ite_eq_left hzero, Nat.cast_zero]
          positivity
        · simpa only [R, ite_eq_right hhigh, ite_eq_right hzero] using hR z
    · by_cases hskip : (∀ i, 1 ≤ a i z) ∨ (∀ i, a i z = 0)
      · simp only [K, ite_eq_left hskip, Nat.cast_zero]
        positivity
      · simpa only [K, ite_eq_right hskip] using hK z
  · intro z ⟨i, hi⟩ ⟨j, hj⟩
    have hhigh : ¬∀ i, 1 ≤ a i z := fun h => not_lt_of_ge (h j) hj
    have hzero : ¬∀ i, a i z = 0 := by intro h; rw [h i] at hi; linarith
    simp [R, K, hhigh, hzero]
  · intro z hz
    simp [R, K, hz]
  · intro z hz
    have hhigh : ¬∀ i, 1 ≤ a i z := by
      intro h
      obtain ⟨i⟩ := ‹Nonempty A›
      have hi := h i
      rw [hz i] at hi
      linarith
    simp [R, K, hz]

structure BankProfile {A G : Type*} [Fintype A] [Fintype G]
    (a : A → G → ℝ) (t : ℕ) (m P : ℝ) where
  θ : G → ℝ
  u : G → ℝ
  R : G → ℕ
  K : G → ℕ
  u_pos : ∀ z, 0 < u z
  u_lower : ∀ z, m ≤ u z
  u_le : ∀ i z, a i z ≠ 0 → u z ≤ a i z
  R_bound : ∀ z, (R z : ℝ) ≤ 13000 * (Fintype.card A : ℝ)^2 * t / m
  K_bound : ∀ z, (K z : ℝ) ≤ 13000 * (Fintype.card A : ℝ)^2 * t * P / m
  candidate : ∀ z, (∃ i, 0 < a i z) → (∃ i, a i z < 1) →
    R z = columnCopies (fun i => a i z) t m (θ z) (u z) ∧ K z = columnCoins (fun i => a i z) t m (θ z)
  high : ∀ z, (∀ i, 1 ≤ a i z) → R z = Fintype.card A ∧ K z = 0
  zero : ∀ z, (∀ i, a i z = 0) → R z = 0 ∧ K z = 0

theorem exists_bank_profile {A G : Type*} [Fintype A] [Nonempty A] [Fintype G]
    (a : A → G → ℝ) {t : ℕ} {m P : ℝ}
    (ht : 1 ≤ t) (hm : 0 < m) (hm1 : m ≤ 1) (hP : 1 ≤ P)
    (ha : ∀ i z, 0 ≤ a i z) (hmax : ∀ i z, a i z ≤ P)
    (hmin : ∀ i z, 0 < a i z → m ≤ a i z) : Nonempty (BankProfile a t m P) := by
  obtain ⟨θ,u,R,K,hu,hule,hbudget,hcandidate,hhigh,hzero⟩ := exists_profile_banks a ht hm hm1 hP ha hmax hmin
  exact ⟨⟨θ,u,R,K,(fun z => (hu z).1),(fun z => (hu z).2),hule,
    (fun z => (hbudget z).1),(fun z => (hbudget z).2),hcandidate,hhigh,hzero⟩⟩

end FairInventories.FullSupport
