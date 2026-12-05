import FairInventories.FullClasses
import FairInventories.FullColumnTransfers

namespace FairInventories

namespace FullSupport

noncomputable def activeGap {A G : Type*} [DecidableEq G]
    (a : A → G → ℝ) (c : G) (S : Finset G) (i j : A) : ℝ :=
  (insert c S).sup' ⟨c, Finset.mem_insert_self _ _⟩ (fun z => |a i z - a j z|)

noncomputable def separationBase {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (S : Finset G) (t : ℕ) (m : ℝ) (θ : G → ℝ) (i : A) (g : G) : ℕ :=
  ∑ z ∈ S, columnTransfers a c z t m (θ z) i g

theorem separationBase_value {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (S : Finset G) (t : ℕ) (m : ℝ) (θ : G → ℝ) (i j : A) :
    util (a i) (separationBase a c S t m θ j) =
      ∑ z ∈ S, util (a i) (columnTransfers a c z t m (θ z) j) := by
  unfold util separationBase
  simp only [Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem separationBase_ef {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (S : Finset G) {t : ℕ} {m : ℝ} (θ : G → ℝ)
    (ht : 1 ≤ t) (hm : 0 < m) (hc : ∀ i, a i c = 1) (ha : ∀ i z, 0 ≤ a i z) :
    EF a (separationBase a c S t m θ) := by
  intro i j
  rw [separationBase_value, separationBase_value]
  exact Finset.sum_le_sum fun z _ => columnTransfers_ef a c z ht hm hc (fun i => ha i z) i j

theorem separationBase_margin {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (S : Finset G) {t : ℕ} {m : ℝ} (θ : G → ℝ)
    (ht : 1 ≤ t) (hm : 0 < m) (hc : ∀ i, a i c = 1) (ha : ∀ i z, 0 ≤ a i z)
    (hmin : ∀ i z, 0 < a i z → delta t m ≤ a i z)
    (i j : A) (hclass : classOf a S (delta t m) θ i ≠ classOf a S (delta t m) θ j) :
    separation t m + slope t m * activeGap a c S i j <
      util (a i) (separationBase a c S t m θ i) -
        util (a i) (separationBase a c S t m θ j) := by
  classical
  let e := activeGap a c S i j
  have hδ := delta_pos ht hm
  have hwitness : ∃ z ∈ S, shiftedLabel (delta t m) (θ z) (a i z) ≠
      shiftedLabel (delta t m) (θ z) (a j z) := different_class_witness hδ ha hmin hclass
  have hcolumn : ∃ z ∈ S,
      shiftedLabel (delta t m) (θ z) (a i z) ≠ shiftedLabel (delta t m) (θ z) (a j z) ∧
      (e < 2 * delta t m ∨ e ≤ |a i z - a j z|) := by
    by_cases hsmall : e < 2 * delta t m
    · obtain ⟨z, hz, hchange⟩ := hwitness
      exact ⟨z, hz, hchange, Or.inl hsmall⟩
    · obtain ⟨z, hz, heq⟩ := Finset.exists_mem_eq_sup' (s := insert c S)
        ⟨c, Finset.mem_insert_self _ _⟩ (fun z => |a i z - a j z|)
      have heq' : e = |a i z - a j z| := heq
      have hzc : z ≠ c := by
        intro hz'
        subst z
        rw [hc, hc, sub_self, abs_zero] at heq'
        linarith
      have hzS : z ∈ S := (Finset.mem_insert.mp hz).resolve_left hzc
      have hchange : shiftedLabel (delta t m) (θ z) (a i z) ≠
          shiftedLabel (delta t m) (θ z) (a j z) := by
        intro hlabels
        have hd := same_label_diameter hδ hlabels
        rw [← heq'] at hd
        linarith
      exact ⟨z, hzS, hchange, Or.inr heq'.le⟩
  obtain ⟨z₀, hz₀, hchange, he⟩ := hcolumn
  have hmargin := columnTransfers_margin a c z₀ ht hm hc (fun i => ha i z₀) i j hchange he
  let gain (z : G) := util (a i) (columnTransfers a c z t m (θ z) i) -
    util (a i) (columnTransfers a c z t m (θ z) j)
  have hnonneg (z : G) : 0 ≤ gain z := sub_nonneg.mpr
    (columnTransfers_ef a c z ht hm hc (fun i => ha i z) i j)
  have hsum := Finset.single_le_sum (s := S) (fun z _ => hnonneg z) hz₀
  have htotal : (∑ z ∈ S, gain z) = util (a i) (separationBase a c S t m θ i) -
      util (a i) (separationBase a c S t m θ j) := by
    rw [separationBase_value, separationBase_value, ← Finset.sum_sub_distrib]
  exact hmargin.trans_le (by simpa only [gain, htotal] using hsum)

theorem same_class_columnCut {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (S : Finset G) {t : ℕ} {m : ℝ} (θ : G → ℝ)
    (ht : 1 ≤ t) (hm : 0 < m) (ha : ∀ i z, 0 ≤ a i z)
    {i j : A} (hclass : classOf a S (delta t m) θ i = classOf a S (delta t m) θ j)
    {z : G} (hz : z ∈ S) (d : Fin ((allBids (fun i => a i z)).card - 1))
    (hcut : cutSelected (fun i => a i z) (delta t m) (θ z) d) :
    columnCut a c z t m d i = columnCut a c z t m d j := by
  classical
  let b := allOrderedBids (fun i => a i z)
  let l := adjacentLower b d
  let u := adjacentUpper b d
  have hlu : l < u := b.strictMono (by change d.val < d.val + 1; omega)
  have hl : 0 ≤ l := allOrderedBids_nonneg (fun i => a i z) _
  have hside : u ≤ a i z ↔ u ≤ a j z := by
    by_cases hi0 : a i z = 0
    · have hj0 : a j z = 0 := (bidSegment_zero_iff (same_class_segment hclass hz)).mp hi0
      have hu : ¬u ≤ 0 := by linarith
      simp [hi0, hj0, hu]
    · have hlabels := bidSegment_label_eq (same_class_segment hclass hz) hi0
      exact same_label_cut_side (delta_pos ht hm) hlu hcut hlabels
        (all_bid_no_between (fun i => a i z) d i (ha i z))
        (all_bid_no_between (fun i => a i z) d j (ha j z))
  by_cases hi : u ≤ a i z
  · have hj := hside.mp hi
    dsimp only [u, b] at hi hj
    simp only [columnCut, ordinaryCut, hi, hj, reduceIte]
  · have hj : ¬u ≤ a j z := fun hj => hi (hside.mpr hj)
    dsimp only [u, b] at hi hj
    simp only [columnCut, ordinaryCut, hi, hj, reduceIte]

theorem same_class_separationBase {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (S : Finset G) {t : ℕ} {m : ℝ} (θ : G → ℝ)
    (ht : 1 ≤ t) (hm : 0 < m) (ha : ∀ i z, 0 ≤ a i z)
    {i j : A} (hclass : classOf a S (delta t m) θ i = classOf a S (delta t m) θ j) :
    separationBase a c S t m θ i = separationBase a c S t m θ j := by
  classical
  funext g
  unfold separationBase
  apply Finset.sum_congr rfl
  intro z hz
  unfold columnTransfers
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : cutSelected (fun i => a i z) (delta t m) (θ z) d
  · rw [ite_eq_left hd, ite_eq_left hd]
    exact congrFun (same_class_columnCut a c S θ ht hm ha hclass hz d hd) g
  · rw [ite_eq_right hd, ite_eq_right hd]

end FullSupport

end FairInventories
