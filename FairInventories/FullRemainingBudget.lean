import FairInventories.FullBase

namespace FairInventories.FullSupport

theorem remaining_column_budget {A G : Type*} [Fintype A] [Nonempty A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c : G) {t : ℕ} {m P : ℝ} (B : BankProfile a t m P) (k : G → ℕ)
    (p : G → ℝ) (ha : ∀ i z, 0 ≤ a i z) (hp : ∀ z, 0 ≤ p z)
    (hzero : ∀ z, (∀ i, a i z = 0) → p z = 0) {z : G} (hzc : z ≠ c) :
    (if z ∈ activeSet a c B.R k then (B.K z : ℝ) else 0) +
      ((Fintype.card A : ℝ) - 1) * (p z * remainingInventory a c B.R k (activeSet a c B.R k) z) ≤
      columnBudget (Fintype.card A) (B.R z) (B.K z) (p z) := by
  classical
  let S := activeSet a c B.R k
  let F := remainingInventory a c B.R k S
  let n : ℝ := Fintype.card A
  have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := A)
  have hsecond (hF : (F z : ℝ) ≤ n - 1) :
      (B.K z : ℝ) + (n - 1) * (p z * F z) ≤ columnBudget (Fintype.card A) (B.R z) (B.K z) (p z) := by
    have hmul := mul_le_mul_of_nonneg_left hF (mul_nonneg (show 0 ≤ n - 1 by linarith) (hp z))
    calc
      _ ≤ (B.K z : ℝ) + (n - 1) * (p z * (n - 1)) := by nlinarith only [hmul]
      _ = (B.K z : ℝ) + (n - 1)^2 * p z := by ring
      _ ≤ _ := le_max_right _ _
  change (if z ∈ S then (B.K z : ℝ) else 0) + (n - 1) * (p z * F z) ≤ _
  by_cases hz : z ∈ S
  · rw [ite_eq_left hz]
    have hf := remainingInventory_active_lt a c B.R k hz
    have hfNat : F z + 1 ≤ Fintype.card A := hf
    have hf' : (F z : ℝ) + 1 ≤ n := by dsimp only [n]; exact_mod_cast hfNat
    exact hsecond (by linarith)
  · rw [ite_eq_right hz, zero_add]
    by_cases hhigh : ∀ i, 1 ≤ a i z
    · have hK := (B.high z hhigh).2
      have hf := remainingInventory_high_lt a c B.R k hzc hhigh
      have hfNat : F z + 1 ≤ Fintype.card A := hf
      have hf' : (F z : ℝ) + 1 ≤ n := by dsimp only [n]; exact_mod_cast hfNat
      have hs := hsecond (by linarith)
      simpa only [hK, Nat.cast_zero, zero_add] using hs
    · by_cases hzeroCol : ∀ i, a i z = 0
      · have hzp := hzero z hzeroCol
        simp only [hzp, zero_mul, mul_zero]
        exact columnBudget_nonneg (p := 0) (by norm_num)
      · have hpos : ∃ i, 0 < a i z := by
          obtain ⟨i, hi⟩ := not_forall.mp hzeroCol
          exact ⟨i, lt_of_le_of_ne (ha i z) (Ne.symm hi)⟩
        have hbelow : ∃ i, a i z < 1 := by
          obtain ⟨i, hi⟩ := not_forall.mp hhigh
          exact ⟨i, lt_of_not_ge hi⟩
        obtain ⟨hF, hk⟩ := remainingInventory_inactive a c B.R k hzc hpos hbelow hz
        have hF' : (F z : ℝ) + 1 ≤ B.R z := by rw [show F z = k z from hF]; exact_mod_cast hk
        have hmul := mul_le_mul_of_nonneg_left (show (F z : ℝ) ≤ (B.R z : ℝ) - 1 by linarith)
          (mul_nonneg (show 0 ≤ n - 1 by linarith) (hp z))
        calc
          _ ≤ (n - 1) * (p z * ((B.R z : ℝ) - 1)) := by nlinarith only [hmul]
          _ = (n - 1) * ((B.R z : ℝ) - 1) * p z := by ring
          _ ≤ _ := le_max_left _ _

theorem remaining_inventory_budget {A G : Type*} [Fintype A] [Nonempty A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c : G) {t : ℕ} {m P : ℝ} (B : BankProfile a t m P) (k : G → ℕ)
    (p : G → ℝ) (ha : ∀ i z, 0 ≤ a i z) (hp : ∀ z, 0 ≤ p z)
    (hzero : ∀ z, (∀ i, a i z = 0) → p z = 0) :
    (∑ z ∈ activeSet a c B.R k, (B.K z : ℝ)) + ((Fintype.card A : ℝ) - 1) *
      (∑ z ∈ Finset.univ.erase c, p z * remainingInventory a c B.R k (activeSet a c B.R k) z) ≤
      ∑ z ∈ Finset.univ.erase c, columnBudget (Fintype.card A) (B.R z) (B.K z) (p z) := by
  classical
  let S := activeSet a c B.R k
  have hsub : S ⊆ Finset.univ.erase c := by
    intro z hz
    exact Finset.mem_erase.mpr ⟨((activeSet_spec a c B.R k z).mp hz).1, Finset.mem_univ _⟩
  have hsumK : (∑ z ∈ Finset.univ.erase c, if z ∈ S then (B.K z : ℝ) else 0) = ∑ z ∈ S, (B.K z : ℝ) := by
    calc
      _ = ∑ z ∈ S, if z ∈ S then (B.K z : ℝ) else 0 :=
        (Finset.sum_subset hsub (fun z _ hz => by simp [hz])).symm
      _ = _ := Finset.sum_congr rfl fun z hz => ite_eq_left hz
  have hs := Finset.sum_le_sum (s := Finset.univ.erase c) fun z hz =>
    remaining_column_budget a c B k p ha hp hzero (Finset.ne_of_mem_erase hz)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  dsimp only [S] at hsumK
  rw [hsumK] at hs
  exact hs

theorem budget_finances_remaining {A G : Type*} [Fintype A] [Nonempty A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c : G) {t : ℕ} {m P : ℝ} (B : BankProfile a t m P) (k : G → ℕ)
    (p : G → ℝ) (ha : ∀ i z, 0 ≤ a i z) (hp : ∀ z, 0 ≤ p z)
    (hzero : ∀ z, (∀ i, a i z = 0) → p z = 0)
    (hstock : budget (Fintype.card A) t m P c B.R B.K p ≤ k c) :
    (Fintype.card A : ℝ) * reserve t m +
      Fintype.card A * ⌈2 * residualBound t + 2 * t + 4 + t * P⌉₊ +
      (∑ z ∈ activeSet a c B.R k, (B.K z : ℝ)) + ((Fintype.card A : ℝ) - 1) *
      (∑ z ∈ Finset.univ.erase c, p z * remainingInventory a c B.R k (activeSet a c B.R k) z) ≤ k c := by
  have hs := remaining_inventory_budget a c B k p ha hp hzero
  have hceil := Nat.le_ceil (∑ z ∈ Finset.univ.erase c, columnBudget (Fintype.card A) (B.R z) (B.K z) (p z))
  have hk : (budget (Fintype.card A) t m P c B.R B.K p : ℝ) ≤ k c := by exact_mod_cast hstock
  unfold budget at hk
  push_cast at hk
  nlinarith

end FairInventories.FullSupport
