import FairInventories.FullBidSegments
import FairInventories.FullCutAllocation

namespace FairInventories

namespace FullSupport

noncomputable def columnCut {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (c z : G) (t : ℕ) (m : ℝ)
    (d : Fin ((allBids (fun i => a i z)).card - 1)) : A → G → ℕ :=
  let b := allOrderedBids (fun i => a i z)
  ordinaryCut a c z (cutCopies t m (adjacentUpper b d - adjacentLower b d))
    (adjacentLower b d) (adjacentUpper b d)

theorem columnCut_ef {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c z : G) {t : ℕ} {m : ℝ}
    (ht : 1 ≤ t) (hm : 0 < m) (hc : ∀ i, a i c = 1) (ha : ∀ i, 0 ≤ a i z)
    (d : Fin ((allBids (fun i => a i z)).card - 1)) : EF a (columnCut a c z t m d) := by
  apply ordinaryCut_ef a c z ht hm
  · exact allOrderedBids_nonneg (fun i => a i z) _
  · exact (allOrderedBids (fun i => a i z)).strictMono (by change d.val < d.val + 1; omega)
  · exact hc
  · exact fun i => all_bid_no_between (fun i => a i z) d i (ha i)

theorem columnCut_separates_with_margin {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c z : G) {t : ℕ} {m θ e : ℝ}
    (ht : 1 ≤ t) (hm : 0 < m) (hc : ∀ i, a i c = 1) (ha : ∀ i, 0 ≤ a i z)
    (i j : A) (hchange : shiftedLabel (delta t m) θ (a i z) ≠ shiftedLabel (delta t m) θ (a j z))
    (he : e < 2 * delta t m ∨ e ≤ |a i z - a j z|) :
    ∃ d : Fin ((allBids (fun i => a i z)).card - 1),
      shiftedLabel (delta t m) θ (adjacentLower (allOrderedBids (fun i => a i z)) d) ≠
        shiftedLabel (delta t m) θ (adjacentUpper (allOrderedBids (fun i => a i z)) d) ∧
      separation t m + slope t m * e <
        util (a i) (columnCut a c z t m d i) - util (a i) (columnCut a c z t m d j) := by
  classical
  let b := allOrderedBids (fun i => a i z)
  obtain ⟨ii, hii⟩ := all_bid_index (fun i => a i z) i (ha i)
  obtain ⟨jj, hjj⟩ := all_bid_index (fun i => a i z) j (ha j)
  have hchange' : shiftedLabel (delta t m) θ (b ii) ≠ shiftedLabel (delta t m) θ (b jj) := by
    simpa only [b, hii, hjj] using hchange
  obtain ⟨d, hcut, hρg, hρe, hopp⟩ := separating_adjacent_gap b (delta_pos ht hm) ii jj hchange'
  let l := adjacentLower b d
  let u := adjacentUpper b d
  let ρ := |a i z - (l + u) / 2|
  have hlu : l < u := b.strictMono (by change d.val < d.val + 1; omega)
  have hl : 0 ≤ l := allOrderedBids_nonneg (fun i => a i z) _
  have hii' : b ii = a i z := hii
  have hjj' : b jj = a j z := hjj
  simp only [hii', hjj'] at hρg hρe hopp
  have hρg' : (u - l) / 2 ≤ ρ := hρg
  have hρe' : (|a i z - a j z| - delta t m) / 2 ≤ ρ := hρe
  have hopp' : (u ≤ a i z ∧ a j z ≤ l) ∨ (a i z ≤ l ∧ u ≤ a j z) := by
    rcases hopp with ⟨hi, hj⟩ | ⟨hj, hi⟩
    · exact Or.inr ⟨hi, hj⟩
    · exact Or.inl ⟨hi, hj⟩
  have hadv := ordinaryCut_advantage a c z (cutCopies t m (u - l)) hl hlu hc i j hopp'
  have hmargin : separation t m + slope t m * e <
      (cutCopies t m (u - l) : ℝ) * ρ - 1 := by
    by_cases hsmall : e < 2 * delta t m
    · have h := small_gap_margin ht hm (sub_pos.mpr hlu) hsmall
      have hmul := mul_le_mul_of_nonneg_left hρg'
        (Nat.cast_nonneg (cutCopies t m (u - l)) : (0 : ℝ) ≤ cutCopies t m (u - l))
      nlinarith
    · have hegap : e ≤ |a i z - a j z| := he.resolve_left hsmall
      have hρ : e / 4 ≤ ρ := by linarith
      exact large_gap_margin ht hm (sub_pos.mpr hlu) hρg' hρ
  refine ⟨d, hcut, ?_⟩
  change separation t m + slope t m * e <
    util (a i) (ordinaryCut a c z (cutCopies t m (u - l)) l u i) -
      util (a i) (ordinaryCut a c z (cutCopies t m (u - l)) l u j)
  exact hmargin.trans hadv

theorem columnCut_separates {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c z : G) {t : ℕ} {m θ : ℝ}
    (ht : 1 ≤ t) (hm : 0 < m) (hc : ∀ i, a i c = 1) (ha : ∀ i, 0 ≤ a i z)
    (i j : A) (hchange : shiftedLabel (delta t m) θ (a i z) ≠ shiftedLabel (delta t m) θ (a j z)) :
    ∃ d : Fin ((allBids (fun i => a i z)).card - 1),
      shiftedLabel (delta t m) θ (adjacentLower (allOrderedBids (fun i => a i z)) d) ≠
        shiftedLabel (delta t m) θ (adjacentUpper (allOrderedBids (fun i => a i z)) d) ∧
      separation t m + slope t m * |a i z - a j z| <
        util (a i) (columnCut a c z t m d i) - util (a i) (columnCut a c z t m d j) :=
  columnCut_separates_with_margin a c z ht hm hc ha i j hchange (Or.inr le_rfl)

end FullSupport

end FairInventories
