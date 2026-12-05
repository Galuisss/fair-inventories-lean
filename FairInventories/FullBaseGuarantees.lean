import FairInventories.FullMultiSetup
import FairInventories.FullTailProtection
import FairInventories.FullCorrections

namespace FairInventories.FullSupport

variable {A G : Type*} [Fintype A] [Nonempty A] [Fintype G] [DecidableEq A] [DecidableEq G]

theorem MultiSetup.payment_reserve (a : A → G → ℝ) (c : G) {t : ℕ} {m P : ℝ}
    {B : BankProfile a t m P} {k : G → ℕ} {p : G → ℝ}
    (U : MultiSetup a c B k p) (hm : 0 < m) (hc : ∀ i, a i c = 1) (i : A) :
    reserve t m ≤ inventoryBase a c B.R k (activeSet a c B.R k) t m B.θ B.u i
      (U.pay (multiClassOf a c B k i)) := by
  let b := U.pay (multiClassOf a c B k i)
  have hb : b ∈ insert c (activeSet a c B.R k) := U.pay_mem _
  have hpos : 0 < a i b := by rw [← U.price_eq i]; exact hm.trans_le (U.price_bounds i).1
  change reserve t m ≤ inventoryBase a c B.R k (activeSet a c B.R k) t m B.θ B.u i b
  rcases Finset.mem_insert.mp hb with hbc | hbS
  · rw [show b = c from hbc]
    simp only [inventoryBase, Pi.add_apply, positiveRounds, hc, zero_lt_one, ite_true]
    simp only [inventoryQuota, ite_true]
    omega
  · have hbc : b ≠ c := ((activeSet_spec a c B.R k b).mp hbS).1
    exact (Nat.le_add_right (reserve t m) 10).trans
      (inventoryBase_reserve a c B.R k _ t m B.θ B.u i hbS hbc hpos)

theorem inventoryBase_class_correction_reserve (a : A → G → ℝ) (c : G) {t : ℕ} {m P : ℝ}
    (B : BankProfile a t m P) (k : G → ℕ) (h : A → ℝ)
    (ha : ∀ i z, 0 ≤ a i z) (C : MultiClass a c B k)
    (i : {i : A // multiClassOf a c B k i = C}) (z : G)
    (hz : z ∈ correctionTypes (fun i : {i : A // multiClassOf a c B k i = C} => a i.val)
      (fun i => h i.val) (activeSet a c B.R k)) :
    reserve t m + 10 ≤
      inventoryBase a c B.R k (activeSet a c B.R k) t m B.θ B.u i.val z := by
  obtain ⟨hzS, j, hj, _⟩ := Finset.mem_filter.mp hz
  have hclass : multiClassOf a c B k i.val = multiClassOf a c B k j.val :=
    i.property.trans j.property.symm
  have hpos : 0 < a i.val z := (same_class_support hclass hzS (ha i.val z) (ha j.val z)).mpr hj
  exact inventoryBase_reserve a c B.R k _ t m B.θ B.u i.val hzS
    ((activeSet_spec a c B.R k z).mp hzS).1 hpos

theorem inventoryBase_no_zero_good (a : A → G → ℝ) (c : G) (R k : G → ℕ)
    (S : Finset G) (t : ℕ) (m : ℝ) (θ u : G → ℝ) (i : A) (z : G)
    (hzc : z ≠ c) (hiz : a i z = 0) :
    inventoryBase a c R k S t m θ u i z = 0 := by
  have hbank : bankAllocation a c S t m θ u i z = 0 := by
    apply Finset.sum_eq_zero
    intro g hg
    by_cases hgz : g = z
    · subst g
      simp only [columnPreallocation, Pi.add_apply]
      have hsep : columnTransfers a c z t m (θ z) i z = 0 := by
        apply Finset.sum_eq_zero
        intro d _
        split_ifs
        · have hupper : 0 < adjacentUpper (allOrderedBids (fun i => a i z)) d := by
            have hl := allOrderedBids_nonneg (fun i => a i z) (⟨d.val, by omega⟩ : Fin (allBids (fun i => a i z)).card)
            have hlt := (allOrderedBids (fun i => a i z)).strictMono
              (show (⟨d.val, by omega⟩ : Fin (allBids (fun i => a i z)).card) <
                ⟨d.val + 1, by omega⟩ from by change d.val < d.val + 1; omega)
            change 0 < adjacentUpper (allOrderedBids (fun i => a i z)) d
            dsimp [adjacentLower, adjacentUpper] at *
            linarith
          have hn : ¬adjacentUpper (allOrderedBids (fun i => a i z)) d ≤ a i z := by
            rw [hiz]; linarith
          simp [columnCut, ordinaryCut, hn, Pi.single_eq_of_ne hzc]
        · rfl
      rw [hsep]
      simp [zeroCut, hiz, Pi.single_eq_of_ne hzc]
    · exact columnPreallocation_other a c g t m (θ g) (u g) i hzc (Ne.symm hgz)
  simp [inventoryBase, hbank, positiveRounds, hiz]

theorem inventoryBase_held_source (a : A → G → ℝ) (c : G) (R k : G → ℕ)
    (S : Finset G) (t : ℕ) (m : ℝ) (θ u : G → ℝ)
    (ha : ∀ i z, 0 ≤ a i z) (j : A) (z : G)
    (hz : 0 < inventoryBase a c R k S t m θ u j z) :
    z = c ∨ (z ∈ S ∧ 0 < a j z) ∨ (∀ i, 1 ≤ a i z) := by
  by_cases hzc : z = c
  · exact Or.inl hzc
  · right
    by_cases hzS : z ∈ S
    · left
      refine ⟨hzS, ?_⟩
      by_contra hn
      have hzero : a j z = 0 := le_antisymm (not_lt.mp hn) (ha j z)
      rw [inventoryBase_no_zero_good a c R k S t m θ u j z hzc hzero] at hz
      omega
    · right
      by_contra hn
      have hb := bankAllocation_outside a c S t m θ u hzc hzS j
      simp [inventoryBase, hb, positiveRounds, inventoryQuota, hzc, hzS, hn] at hz

theorem inventoryBase_class_held_source (a : A → G → ℝ) (c : G) {t : ℕ} {m P : ℝ}
    (B : BankProfile a t m P) (k : G → ℕ) (ha : ∀ i z, 0 ≤ a i z)
    (i j : A) (hij : multiClassOf a c B k i = multiClassOf a c B k j)
    (z : G)
    (hz : 0 < inventoryBase a c B.R k (activeSet a c B.R k) t m B.θ B.u j z) :
    z = c ∨ (z ∈ activeSet a c B.R k ∧ 0 < a i z) ∨ (∀ l, 1 ≤ a l z) := by
  rcases inventoryBase_held_source a c B.R k _ t m B.θ B.u ha j z hz with hc | ⟨hzS, hp⟩ | hh
  · exact Or.inl hc
  · exact Or.inr (Or.inl ⟨hzS, (same_class_support hij hzS (ha i z) (ha j z)).mpr hp⟩)
  · exact Or.inr (Or.inr hh)

theorem inventoryBase_bank_split (a : A → G → ℝ) (c : G) (R k : G → ℕ)
    (S : Finset G) (t : ℕ) (m : ℝ) (θ u : G → ℝ) (i : A) :
    inventoryBase a c R k S t m θ u i =
      separationBase a c S t m θ i + zeroBank a c S t u i +
        positiveRounds a (inventoryQuota a c R k S t m) i := by
  funext z
  simp only [inventoryBase, bankAllocation, columnPreallocation, separationBase, zeroBank,
    Pi.add_apply, Finset.sum_add_distrib]

theorem inventoryBase_tail_margin (a : A → G → ℝ) (c : G) (R k : G → ℕ)
    (S : Finset G) {t : ℕ} {m : ℝ} (θ u : G → ℝ) (ignored : G → ℕ)
    (ht : 1 ≤ t) (hm : 0 < m) (hc : ∀ i, a i c = 1) (ha : ∀ i z, 0 ≤ a i z)
    (hmin : ∀ i z, 0 < a i z → delta t m ≤ a i z)
    (hu : ∀ z ∈ S, 0 < u z)
    (hpos : ∀ i z, z ∈ S → a i z ≠ 0 → u z ≤ a i z)
    (i j : A) (hclass : classOf a S (delta t m) θ i ≠ classOf a S (delta t m) θ j)
    (hcount : ∀ z ∈ S, ignored z ≤ Fintype.card A)
    (hoff : ∀ z, z ∉ S → ignored z = 0)
    (htarget : ∀ z, 0 < ignored z → a j z = 0) :
    separation t m + slope t m * activeGap a c S i j +
      (if (∀ z ∈ S, a i z = 0 ↔ a j z = 0) then (0 : ℝ) else zeroBonus t) <
      util (a i) (inventoryBase a c R k S t m θ u i) -
        util (a i) (inventoryBase a c R k S t m θ u j) - util (a i) ignored := by
  have hsep := separationBase_margin a c S θ ht hm hc ha hmin i j hclass
  have hzero := zeroBank_tail_protection a c S t u ignored hc hu hpos i j hcount hoff htarget
  have hr := positiveRounds_ef ha (inventoryQuota a c R k S t m) i j
  rw [inventoryBase_bank_split, inventoryBase_bank_split]
  simp only [util_add]
  linarith

end FairInventories.FullSupport
