import FairInventories.FullColumnBudget
import FairInventories.FullSeparation

namespace FairInventories.FullSupport

noncomputable def bankAllocation {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (S : Finset G) (t : ℕ) (m : ℝ) (θ u : G → ℝ) (i : A) (g : G) : ℕ :=
  ∑ z ∈ S, columnPreallocation a c z t m (θ z) (u z) i g

theorem bankAllocation_value {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (S : Finset G) (t : ℕ) (m : ℝ) (θ u : G → ℝ) (i j : A) :
    util (a i) (bankAllocation a c S t m θ u j) =
      ∑ z ∈ S, util (a i) (columnPreallocation a c z t m (θ z) (u z) j) := by
  unfold util bankAllocation
  simp only [Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem bankAllocation_ef {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (S : Finset G) {t : ℕ} {m : ℝ} (θ u : G → ℝ)
    (ht : 1 ≤ t) (hm : 0 < m) (hc : ∀ i, a i c = 1) (ha : ∀ i z, 0 ≤ a i z)
    (hu : ∀ z ∈ S, 0 < u z) (hpos : ∀ i z, z ∈ S → a i z ≠ 0 → u z ≤ a i z) :
    EF a (bankAllocation a c S t m θ u) := by
  intro i j
  rw [bankAllocation_value, bankAllocation_value]
  exact Finset.sum_le_sum fun z hz => columnPreallocation_ef a c z ht hm (hu z hz) hc
    (fun i => ha i z) (fun i hi => hpos i z hz hi) i j

theorem bankAllocation_type {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (S : Finset G) (t : ℕ) (m : ℝ) (θ u : G → ℝ)
    (ha : ∀ i z, 0 ≤ a i z) {z : G} (hzc : z ≠ c) (hz : z ∈ S) :
    (∑ i, bankAllocation a c S t m θ u i z) + positiveCount (fun i => a i z) * (10 + reserve t m) =
      columnCopies (fun i => a i z) t m (θ z) (u z) := by
  have hpoint (i : A) : bankAllocation a c S t m θ u i z = columnPreallocation a c z t m (θ z) (u z) i z := by
    apply Finset.sum_eq_single z
    · intro g _ hgz
      exact columnPreallocation_other a c g t m (θ g) (u g) i hzc (Ne.symm hgz)
    · intro hn
      exact (hn hz).elim
  simp_rw [hpoint]
  exact (columnPreallocation_stock a c z t m (θ z) (u z) hzc.symm (fun i => ha i z)).1

theorem bankAllocation_coin {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (S : Finset G) (t : ℕ) (m : ℝ) (θ u : G → ℝ)
    (hcS : c ∉ S) (ha : ∀ i z, 0 ≤ a i z) :
    (∑ i, bankAllocation a c S t m θ u i c) = ∑ z ∈ S, columnCoins (fun i => a i z) t m (θ z) := by
  unfold bankAllocation
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  exact (columnPreallocation_stock a c z t m (θ z) (u z)
    (by intro h; subst z; exact hcS hz) (fun i => ha i z)).2

theorem bankAllocation_outside {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (S : Finset G) (t : ℕ) (m : ℝ) (θ u : G → ℝ)
    {z : G} (hzc : z ≠ c) (hz : z ∉ S) (i : A) : bankAllocation a c S t m θ u i z = 0 := by
  apply Finset.sum_eq_zero
  intro g hg
  exact columnPreallocation_other a c g t m (θ g) (u g) i hzc (fun h => hz (h.symm ▸ hg))

theorem bankAllocation_margin {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (S : Finset G) {t : ℕ} {m : ℝ} (θ u : G → ℝ)
    (ht : 1 ≤ t) (hm : 0 < m) (hc : ∀ i, a i c = 1) (ha : ∀ i z, 0 ≤ a i z)
    (hmin : ∀ i z, 0 < a i z → delta t m ≤ a i z)
    (hu : ∀ z ∈ S, 0 < u z) (hpos : ∀ i z, z ∈ S → a i z ≠ 0 → u z ≤ a i z)
    (i j : A) (hclass : classOf a S (delta t m) θ i ≠ classOf a S (delta t m) θ j) :
    separation t m + slope t m * activeGap a c S i j <
      util (a i) (bankAllocation a c S t m θ u i) -
        util (a i) (bankAllocation a c S t m θ u j) := by
  have h := separationBase_margin a c S θ ht hm hc ha hmin i j hclass
  have hzero (z : G) (hz : z ∈ S) := zeroCut_ef a c z (Fintype.card A) (zeroBonus t)
    (hu z hz) hc (fun i hi => hpos i z hz hi) i j
  have hsum : (∑ z ∈ S, util (a i) (zeroCut a c z (Fintype.card A) (zeroBonus t) (u z) j)) ≤
      ∑ z ∈ S, util (a i) (zeroCut a c z (Fintype.card A) (zeroBonus t) (u z) i) :=
    Finset.sum_le_sum fun z hz => hzero z hz
  rw [bankAllocation_value, bankAllocation_value]
  simp only [columnPreallocation, util_add, Finset.sum_add_distrib]
  rw [separationBase_value, separationBase_value] at h
  linarith

theorem bankAllocation_same_class {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (S : Finset G) {t : ℕ} {m : ℝ} (θ u : G → ℝ)
    (ht : 1 ≤ t) (hm : 0 < m) (ha : ∀ i z, 0 ≤ a i z)
    {i j : A} (hclass : classOf a S (delta t m) θ i = classOf a S (delta t m) θ j) :
    bankAllocation a c S t m θ u i = bankAllocation a c S t m θ u j := by
  funext g
  unfold bankAllocation
  apply Finset.sum_congr rfl
  intro z hz
  have hordinary : columnTransfers a c z t m (θ z) i = columnTransfers a c z t m (θ z) j := by
    funext g
    unfold columnTransfers
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : cutSelected (fun i => a i z) (delta t m) (θ z) d
    · rw [ite_eq_left hd, ite_eq_left hd]
      exact congrFun (same_class_columnCut a c S θ ht hm ha hclass hz d hd) g
    · rw [ite_eq_right hd, ite_eq_right hd]
  have hzero : zeroCut a c z (Fintype.card A) (zeroBonus t) (u z) i =
      zeroCut a c z (Fintype.card A) (zeroBonus t) (u z) j := by
    have heq := bidSegment_zero_iff (same_class_segment hclass hz)
    unfold zeroCut
    simp only [heq]
  simp only [columnPreallocation, hordinary, hzero]

end FairInventories.FullSupport
