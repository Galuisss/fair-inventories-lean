import FairInventories.FullCosts
import FairInventories.FullColumnTransfers

namespace FairInventories

namespace FullSupport

noncomputable def chosenCopies {A : Type*} [Fintype A] (a : A → ℝ)
    (t : ℕ) (m θ : ℝ) (d : Fin ((allBids a).card - 1)) : ℕ :=
  if cutSelected a (delta t m) θ d then
    cutCopies t m (adjacentUpper (allOrderedBids a) d - adjacentLower (allOrderedBids a) d) else 0

noncomputable def upperCount {A : Type*} [Fintype A] (a : A → ℝ)
    (d : Fin ((allBids a).card - 1)) : ℕ :=
  (Finset.univ.filter fun i => adjacentUpper (allOrderedBids a) d ≤ a i).card

noncomputable def lowerCount {A : Type*} [Fintype A] (a : A → ℝ)
    (d : Fin ((allBids a).card - 1)) : ℕ :=
  (Finset.univ.filter fun i => ¬adjacentUpper (allOrderedBids a) d ≤ a i).card

noncomputable def cutMidpoint {A : Type*} [Fintype A] (a : A → ℝ)
    (d : Fin ((allBids a).card - 1)) : ℝ :=
  (adjacentLower (allOrderedBids a) d + adjacentUpper (allOrderedBids a) d) / 2

noncomputable def positiveCount {A : Type*} [Fintype A] (a : A → ℝ) : ℕ :=
  (Finset.univ.filter fun i => 0 < a i).card

noncomputable def zeroCount {A : Type*} [Fintype A] (a : A → ℝ) : ℕ :=
  (Finset.univ.filter fun i => a i = 0).card

noncomputable def columnCopies {A : Type*} [Fintype A] (a : A → ℝ)
    (t : ℕ) (m θ u : ℝ) : ℕ :=
  stockCost (Fintype.card A) t m u (chosenCopies a t m θ) (upperCount a) (positiveCount a)

noncomputable def columnCoins {A : Type*} [Fintype A] (a : A → ℝ)
    (t : ℕ) (m θ : ℝ) : ℕ :=
  coinCost t (chosenCopies a t m θ) (lowerCount a) (cutMidpoint a) (zeroCount a)

theorem columnTransfers_type_stock {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (c z : G) (t : ℕ) (m θ : ℝ) (hcz : c ≠ z) :
    (∑ i, columnTransfers a c z t m θ i z) =
      ∑ d, upperCount (fun i => a i z) d * chosenCopies (fun i => a i z) t m θ d := by
  classical
  unfold columnTransfers
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : cutSelected (fun i => a i z) (delta t m) θ d
  · simp only [ite_eq_left hd, chosenCopies]
    exact (ordinaryCut_stock a c z _ _ _ hcz).1
  · simp only [ite_eq_right hd, chosenCopies, Finset.sum_const_zero]
    simp

theorem columnTransfers_coin_stock {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (c z : G) (t : ℕ) (m θ : ℝ) (hcz : c ≠ z) :
    (∑ i, columnTransfers a c z t m θ i c) =
      ∑ d, lowerCount (fun i => a i z) d *
        ⌈(chosenCopies (fun i => a i z) t m θ d : ℝ) * cutMidpoint (fun i => a i z) d⌉₊ := by
  classical
  unfold columnTransfers
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : cutSelected (fun i => a i z) (delta t m) θ d
  · simp only [ite_eq_left hd, chosenCopies]
    have hs := (ordinaryCut_stock a c z
      (cutCopies t m (adjacentUpper (allOrderedBids (fun i => a i z)) d -
        adjacentLower (allOrderedBids (fun i => a i z)) d))
      (adjacentLower (allOrderedBids (fun i => a i z)) d)
      (adjacentUpper (allOrderedBids (fun i => a i z)) d) hcz).2
    have hcharge : cutCharge
        (cutCopies t m (adjacentUpper (allOrderedBids (fun i => a i z)) d -
          adjacentLower (allOrderedBids (fun i => a i z)) d))
        (adjacentLower (allOrderedBids (fun i => a i z)) d)
        (adjacentUpper (allOrderedBids (fun i => a i z)) d) =
        ⌈(cutCopies t m (adjacentUpper (allOrderedBids (fun i => a i z)) d -
          adjacentLower (allOrderedBids (fun i => a i z)) d) : ℝ) * cutMidpoint (fun i => a i z) d⌉₊ := by
      unfold cutCharge cutMidpoint
      congr 1
      ring
    rw [hcharge] at hs
    exact hs
  · simp only [ite_eq_right hd, chosenCopies, Finset.sum_const_zero]
    simp

theorem zeroCut_stock {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (c z : G) (n J : ℕ) (u : ℝ) (hcz : c ≠ z)
    (ha : ∀ i, 0 ≤ a i z) :
    (∑ i, zeroCut a c z n J u i z) = positiveCount (fun i => a i z) * (n + ⌈2 * (J : ℝ) / u⌉₊) ∧
    (∑ i, zeroCut a c z n J u i c) = zeroCount (fun i => a i z) * J := by
  classical
  have hz (i : A) : zeroCut a c z n J u i z =
      if 0 < a i z then n + ⌈2 * (J : ℝ) / u⌉₊ else 0 := by
    by_cases hi : a i z = 0
    · simp [zeroCut, hi, Ne.symm hcz]
    · have hp : 0 < a i z := lt_of_le_of_ne (ha i) (Ne.symm hi)
      simp [zeroCut, hi, hp]
  have hc' (i : A) : zeroCut a c z n J u i c = if a i z = 0 then J else 0 := by
    unfold zeroCut
    split_ifs <;> simp [hcz]
  constructor
  · simp_rw [hz]
    simp [positiveCount, Finset.sum_ite]
  · simp_rw [hc']
    simp [zeroCount, Finset.sum_ite]

noncomputable def columnPreallocation {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (c z : G) (t : ℕ) (m θ u : ℝ) (i : A) : G → ℕ :=
  columnTransfers a c z t m θ i + zeroCut a c z (Fintype.card A) (zeroBonus t) u i

theorem columnPreallocation_stock {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (c z : G) (t : ℕ) (m θ u : ℝ) (hcz : c ≠ z)
    (ha : ∀ i, 0 ≤ a i z) :
    (∑ i, columnPreallocation a c z t m θ u i z) +
        positiveCount (fun i => a i z) * (10 + reserve t m) = columnCopies (fun i => a i z) t m θ u ∧
      (∑ i, columnPreallocation a c z t m θ u i c) = columnCoins (fun i => a i z) t m θ := by
  have hz := (zeroCut_stock a c z (Fintype.card A) (zeroBonus t) u hcz ha).1
  have hc := (zeroCut_stock a c z (Fintype.card A) (zeroBonus t) u hcz ha).2
  constructor
  · simp only [columnPreallocation, Pi.add_apply, Finset.sum_add_distrib]
    rw [columnTransfers_type_stock a c z t m θ hcz, hz]
    rfl
  · simp only [columnPreallocation, Pi.add_apply, Finset.sum_add_distrib]
    rw [columnTransfers_coin_stock a c z t m θ hcz, hc]
    rfl

theorem columnPreallocation_ef {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c z : G) {t : ℕ} {m θ u : ℝ}
    (ht : 1 ≤ t) (hm : 0 < m) (hu : 0 < u) (hc : ∀ i, a i c = 1)
    (ha : ∀ i, 0 ≤ a i z) (hpositive : ∀ i, a i z ≠ 0 → u ≤ a i z) :
    EF a (columnPreallocation a c z t m θ u) := by
  intro i j
  simp only [columnPreallocation, util_add]
  exact add_le_add (columnTransfers_ef a c z ht hm hc ha i j)
    (zeroCut_ef a c z (Fintype.card A) (zeroBonus t) hu hc hpositive i j)

theorem columnPreallocation_other {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (c z : G) (t : ℕ) (m θ u : ℝ) (i : A) {g : G}
    (hgc : g ≠ c) (hgz : g ≠ z) : columnPreallocation a c z t m θ u i g = 0 := by
  simp only [columnPreallocation, Pi.add_apply]
  have hcut (d : Fin ((allBids (fun i => a i z)).card - 1)) : columnCut a c z t m d i g = 0 := by
    unfold columnCut ordinaryCut
    split_ifs <;> simp [hgc, hgz]
  have htrans : columnTransfers a c z t m θ i g = 0 := by
    unfold columnTransfers
    apply Finset.sum_eq_zero
    intro d _
    split_ifs
    · exact hcut d
    · rfl
  have hzero : zeroCut a c z (Fintype.card A) (zeroBonus t) u i g = 0 := by
    unfold zeroCut
    split_ifs <;> simp [hgc, hgz]
  rw [htrans, hzero, zero_add]

theorem columnPreallocation_holder_positive {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (c z : G) (t : ℕ) (m θ u : ℝ) (i : A)
    (hcz : c ≠ z) (hu : 0 < u) (ha : 0 ≤ a i z)
    (hz : 0 < columnPreallocation a c z t m θ u i z) : 0 < a i z := by
  by_contra h
  have hi : a i z = 0 := by linarith
  have hcut (d : Fin ((allBids (fun i => a i z)).card - 1)) : columnCut a c z t m d i z = 0 := by
    have hl := allOrderedBids_nonneg (fun i => a i z) (⟨d.val, by omega⟩ : Fin (allBids (fun i => a i z)).card)
    have hgap := (allOrderedBids (fun i => a i z)).strictMono (show
      (⟨d.val, by omega⟩ : Fin (allBids (fun i => a i z)).card) < ⟨d.val + 1, by omega⟩ by
        change d.val < d.val + 1; omega)
    have hupp : ¬adjacentUpper (allOrderedBids (fun i => a i z)) d ≤ a i z := by
      unfold adjacentUpper
      rw [hi]
      linarith
    simp [columnCut, ordinaryCut, hupp, Ne.symm hcz]
  have htrans : columnTransfers a c z t m θ i z = 0 := by
    unfold columnTransfers
    apply Finset.sum_eq_zero
    intro d _
    split_ifs
    · exact hcut d
    · rfl
  have hzero : zeroCut a c z (Fintype.card A) (zeroBonus t) u i z = 0 := by
    simp [zeroCut, hi, Ne.symm hcz]
  simp only [columnPreallocation, Pi.add_apply, htrans, hzero, zero_add] at hz
  omega

theorem exists_column_budget {A : Type*} [Fintype A] [Nonempty A]
    (a : A → ℝ) {t : ℕ} {m P u : ℝ}
    (ht : 1 ≤ t) (hm : 0 < m) (hm1 : m ≤ 1) (hP : 1 ≤ P) (hu : m ≤ u)
    (haP : ∀ i, a i ≤ P) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < delta t m ∧
      (columnCopies a t m θ u : ℝ) ≤ 13000 * (Fintype.card A : ℝ) ^ 2 * t / m ∧
      (columnCoins a t m θ : ℝ) ≤ 13000 * (Fintype.card A : ℝ) ^ 2 * t * P / m := by
  classical
  obtain ⟨θ, hθ0, hθδ, hQ⟩ := exists_all_column_transfer_bound a ht hm hm1
  have hn : 1 ≤ Fintype.card A := Fintype.card_pos
  have hupper (d : Fin ((allBids a).card - 1)) : upperCount a d ≤ Fintype.card A :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_univ)
  have hlower (d : Fin ((allBids a).card - 1)) : lowerCount a d ≤ Fintype.card A :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_univ)
  have hpositive : positiveCount a ≤ Fintype.card A :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_univ)
  have hzero : zeroCount a ≤ Fintype.card A :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_univ)
  have hcard : Fintype.card (Fin ((allBids a).card - 1)) ≤ Fintype.card A := by
    rw [Fintype.card_fin, allBids_card, Nat.add_sub_cancel]
    exact positiveBids_card_le a
  have hmid (d : Fin ((allBids a).card - 1)) : 0 ≤ cutMidpoint a d ∧ cutMidpoint a d ≤ P := by
    have hl := allOrderedBids_nonneg a (⟨d.val, by omega⟩ : Fin (allBids a).card)
    have hu0 := allOrderedBids_nonneg a (⟨d.val + 1, by omega⟩ : Fin (allBids a).card)
    have hlP := allOrderedBids_le a (by linarith : 0 ≤ P) haP (⟨d.val, by omega⟩ : Fin (allBids a).card)
    have huP := allOrderedBids_le a (by linarith : 0 ≤ P) haP (⟨d.val + 1, by omega⟩ : Fin (allBids a).card)
    unfold cutMidpoint adjacentLower adjacentUpper
    constructor <;> linarith
  have hQ' : (∑ d, (chosenCopies a t m θ d : ℝ)) ≤ 12593 * Fintype.card A * t / m := by
    simpa only [chosenCopies, Nat.cast_ite, Nat.cast_zero] using hQ
  refine ⟨θ, hθ0, hθδ, ?_, ?_⟩
  · exact stockCost_le (chosenCopies a t m θ) (upperCount a) (positiveCount a)
      hn ht hm hm1 hu hupper hpositive hQ'
  · exact coinCost_le (chosenCopies a t m θ) (lowerCount a) (cutMidpoint a) (zeroCount a)
      hn ht hm hm1 hP hlower hzero hcard hmid hQ'

end FullSupport

end FairInventories
