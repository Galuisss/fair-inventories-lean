import FairInventories.FullBank
import FairInventories.FullProfile
import FairInventories.MixedAdditions

namespace FairInventories.FullSupport

noncomputable def activeSet {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (R k : G → ℕ) : Finset G := by
  classical
  exact Finset.univ.filter fun z => z ≠ c ∧ (∃ i, 0 < a i z) ∧ (∃ i, a i z < 1) ∧ R z ≤ k z

theorem activeSet_spec {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (R k : G → ℕ) (z : G) :
    z ∈ activeSet a c R k ↔ z ≠ c ∧ (∃ i, 0 < a i z) ∧ (∃ i, a i z < 1) ∧ R z ≤ k z := by
  classical
  simp [activeSet]

noncomputable def inventoryQuota {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (R k : G → ℕ) (S : Finset G) (t : ℕ) (m : ℝ) (z : G) : ℕ := by
  classical
  exact if z = c then reserve t m else if z ∈ S then
    reserve t m + 10 + (k z - R z) / positiveCount (fun i => a i z) else
      if ∀ i, 1 ≤ a i z then k z / Fintype.card A else 0

noncomputable def inventoryBase {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (R k : G → ℕ) (S : Finset G) (t : ℕ) (m : ℝ) (θ u : G → ℝ)
    (i : A) : G → ℕ :=
  bankAllocation a c S t m θ u i + positiveRounds a (inventoryQuota a c R k S t m) i

theorem positiveCount_pos {A : Type*} [Fintype A] (a : A → ℝ) (ha : ∃ i, 0 < a i) :
    0 < positiveCount a := by
  classical
  obtain ⟨i, hi⟩ := ha
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

theorem positiveRounds_stock {A G : Type*} [Fintype A]
    (a : A → G → ℝ) (r : G → ℕ) (z : G) :
    (∑ i, positiveRounds a r i z) = positiveCount (fun i => a i z) * r z := by
  classical
  simp [positiveRounds, positiveCount, Finset.sum_ite]

theorem inventoryBase_active_stock {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (R k : G → ℕ) (S : Finset G) (t : ℕ) (m : ℝ) (θ u : G → ℝ)
    (ha : ∀ i z, 0 ≤ a i z) {z : G} (hzc : z ≠ c) (hz : z ∈ S) (hRk : R z ≤ k z)
    (hR : R z = columnCopies (fun i => a i z) t m (θ z) (u z)) :
    (∑ i, inventoryBase a c R k S t m θ u i z) +
      (k z - R z) % positiveCount (fun i => a i z) = k z := by
  classical
  have hbank := bankAllocation_type a c S t m θ u ha hzc hz
  rw [← hR] at hbank
  have hround := positiveRounds_stock a (inventoryQuota a c R k S t m) z
  have hquota : inventoryQuota a c R k S t m z = reserve t m + 10 +
      (k z - R z) / positiveCount (fun i => a i z) := by simp [inventoryQuota, hzc, hz]
  rw [hquota] at hround
  have hsplit := Nat.mod_add_div (k z - R z) (positiveCount (fun i => a i z))
  have hsub := Nat.sub_add_cancel hRk
  simp only [inventoryBase, Pi.add_apply, Finset.sum_add_distrib]
  nlinarith

theorem inventoryBase_outside_stock {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (R k : G → ℕ) (S : Finset G) (t : ℕ) (m : ℝ) (θ u : G → ℝ)
    {z : G} (hzc : z ≠ c) (hz : z ∉ S) :
    (∑ i, inventoryBase a c R k S t m θ u i z) =
      if ∀ i, 1 ≤ a i z then positiveCount (fun i => a i z) * (k z / Fintype.card A) else 0 := by
  classical
  simp only [inventoryBase, Pi.add_apply, Finset.sum_add_distrib]
  simp_rw [bankAllocation_outside a c S t m θ u hzc hz]
  rw [Finset.sum_const_zero, zero_add, positiveRounds_stock]
  simp only [inventoryQuota, ite_eq_right hzc, ite_eq_right hz]
  split_ifs <;> simp

theorem inventoryBase_coin {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (R k : G → ℕ) (S : Finset G) (t : ℕ) (m : ℝ) (θ u : G → ℝ)
    (hcS : c ∉ S) (hc : ∀ i, a i c = 1) (ha : ∀ i z, 0 ≤ a i z) :
    (∑ i, inventoryBase a c R k S t m θ u i c) =
      (∑ z ∈ S, columnCoins (fun i => a i z) t m (θ z)) + Fintype.card A * reserve t m := by
  classical
  simp only [inventoryBase, Pi.add_apply, Finset.sum_add_distrib]
  rw [bankAllocation_coin a c S t m θ u hcS ha]
  congr 1
  simp [positiveRounds, inventoryQuota, hc]

theorem inventoryBase_ef {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (R k : G → ℕ) (S : Finset G) {t : ℕ} {m : ℝ} (θ u : G → ℝ)
    (ht : 1 ≤ t) (hm : 0 < m) (hc : ∀ i, a i c = 1) (ha : ∀ i z, 0 ≤ a i z)
    (hu : ∀ z ∈ S, 0 < u z) (hpos : ∀ i z, z ∈ S → a i z ≠ 0 → u z ≤ a i z) :
    EF a (inventoryBase a c R k S t m θ u) := by
  intro i j
  simp only [inventoryBase, util_add]
  exact add_le_add (bankAllocation_ef a c S θ u ht hm hc ha hu hpos i j)
    (positiveRounds_ef ha (inventoryQuota a c R k S t m) i j)

theorem inventoryBase_same_class {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (R k : G → ℕ) (S : Finset G) {t : ℕ} {m : ℝ} (θ u : G → ℝ)
    (ht : 1 ≤ t) (hm : 0 < m) (hc : ∀ i, a i c = 1) (ha : ∀ i z, 0 ≤ a i z)
    {i j : A} (hclass : classOf a S (delta t m) θ i = classOf a S (delta t m) θ j) :
    inventoryBase a c R k S t m θ u i = inventoryBase a c R k S t m θ u j := by
  have hbank := bankAllocation_same_class a c S θ u ht hm ha hclass
  funext z
  simp only [inventoryBase, Pi.add_apply, congrFun hbank z]
  congr 1
  unfold positiveRounds
  by_cases hzc : z = c
  · subst z; simp [hc]
  · by_cases hz : z ∈ S
    · have hs := same_class_support hclass hz (ha i z) (ha j z)
      simp only [hs]
    · by_cases hhigh : ∀ i, 1 ≤ a i z
      · have hi : 0 < a i z := by linarith [hhigh i]
        have hj : 0 < a j z := by linarith [hhigh j]
        simp only [hi, hj, reduceIte]
      · simp [inventoryQuota, hzc, hz, hhigh]

theorem inventoryBase_reserve {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (R k : G → ℕ) (S : Finset G) (t : ℕ) (m : ℝ) (θ u : G → ℝ)
    (i : A) {z : G} (hz : z ∈ S) (hzc : z ≠ c) (hi : 0 < a i z) :
    reserve t m + 10 ≤ inventoryBase a c R k S t m θ u i z := by
  classical
  simp only [inventoryBase, Pi.add_apply, positiveRounds, ite_eq_left hi]
  have hquota : reserve t m + 10 ≤ inventoryQuota a c R k S t m z := by
    simp [inventoryQuota, hzc, hz]
  omega

noncomputable def remainingInventory {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (R k : G → ℕ) (S : Finset G) (z : G) : ℕ := by
  classical
  exact if z = c then 0 else if z ∈ S then (k z - R z) % positiveCount (fun i => a i z)
    else if ∀ i, 1 ≤ a i z then k z % Fintype.card A else k z

theorem inventoryBase_complete_noncoin {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c : G) {t : ℕ} {m P : ℝ} (B : BankProfile a t m P) (k : G → ℕ)
    (ha : ∀ i z, 0 ≤ a i z) {z : G} (hzc : z ≠ c) :
    (∑ i, inventoryBase a c B.R k (activeSet a c B.R k) t m B.θ B.u i z) +
      remainingInventory a c B.R k (activeSet a c B.R k) z = k z := by
  classical
  let S := activeSet a c B.R k
  change (∑ i, inventoryBase a c B.R k S t m B.θ B.u i z) +
    remainingInventory a c B.R k S z = k z
  by_cases hz : z ∈ S
  · obtain ⟨_, hpos, hbelow, hk⟩ := (activeSet_spec a c B.R k z).mp hz
    have hR := (B.candidate z hpos hbelow).1
    simpa only [remainingInventory, ite_eq_right hzc, ite_eq_left hz] using
      inventoryBase_active_stock a c B.R k S t m B.θ B.u ha hzc hz hk hR
  · have hbase := inventoryBase_outside_stock a c B.R k S t m B.θ B.u hzc hz
    simp only [remainingInventory, ite_eq_right hzc, ite_eq_right hz]
    rw [hbase]
    by_cases hhigh : ∀ i, 1 ≤ a i z
    · have hpos : ∀ i, 0 < a i z := fun i => by linarith [hhigh i]
      have hcount : positiveCount (fun i => a i z) = Fintype.card A := by simp [positiveCount, hpos]
      simp only [ite_eq_left hhigh, hcount]
      exact Nat.div_add_mod (k z) (Fintype.card A)
    · simp [hhigh]

theorem remainingInventory_active_lt {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (R k : G → ℕ) {z : G} (hz : z ∈ activeSet a c R k) :
    remainingInventory a c R k (activeSet a c R k) z < Fintype.card A := by
  classical
  obtain ⟨hzc, hp, _, _⟩ := (activeSet_spec a c R k z).mp hz
  have hpos := positiveCount_pos (fun i => a i z) hp
  have hcount : positiveCount (fun i => a i z) ≤ Fintype.card A :=
    (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  simp only [remainingInventory, ite_eq_right hzc, ite_eq_left hz]
  exact (Nat.mod_lt _ hpos).trans_le hcount

theorem remainingInventory_high_lt {A G : Type*} [Fintype A] [Nonempty A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (R k : G → ℕ) {z : G} (hzc : z ≠ c) (hhigh : ∀ i, 1 ≤ a i z) :
    remainingInventory a c R k (activeSet a c R k) z < Fintype.card A := by
  classical
  have hz : z ∉ activeSet a c R k := by
    intro hz
    obtain ⟨_, _, ⟨i, hi⟩, _⟩ := (activeSet_spec a c R k z).mp hz
    linarith [hhigh i]
  simp only [remainingInventory, ite_eq_right hzc, ite_eq_right hz, ite_eq_left hhigh]
  exact Nat.mod_lt _ Fintype.card_pos

theorem remainingInventory_inactive {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (R k : G → ℕ) {z : G} (hzc : z ≠ c)
    (hp : ∃ i, 0 < a i z) (hbelow : ∃ i, a i z < 1) (hz : z ∉ activeSet a c R k) :
    remainingInventory a c R k (activeSet a c R k) z = k z ∧ k z < R z := by
  classical
  have hhigh : ¬∀ i, 1 ≤ a i z := by
    obtain ⟨i, hi⟩ := hbelow
    intro h
    linarith [h i]
  have hk : k z < R z := by
    by_contra hk
    exact hz ((activeSet_spec a c R k z).mpr ⟨hzc, hp, hbelow, by omega⟩)
  exact ⟨by simp [remainingInventory, hzc, hz, hhigh], hk⟩

end FairInventories.FullSupport
