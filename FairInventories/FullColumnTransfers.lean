import FairInventories.FullColumnCuts

namespace FairInventories

namespace FullSupport

abbrev cutSelected {A : Type*} [Fintype A] (a : A → ℝ) (δ θ : ℝ)
    (d : Fin ((allBids a).card - 1)) : Prop :=
  shiftedLabel δ θ (adjacentLower (allOrderedBids a) d) ≠
    shiftedLabel δ θ (adjacentUpper (allOrderedBids a) d)

noncomputable def columnTransfers {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (c z : G) (t : ℕ) (m θ : ℝ) (i : A) (g : G) : ℕ :=
  ∑ d : Fin ((allBids (fun i => a i z)).card - 1),
    if cutSelected (fun i => a i z) (delta t m) θ d then columnCut a c z t m d i g else 0

theorem columnTransfers_value {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c z : G) (t : ℕ) (m θ : ℝ) (i j : A) :
    util (a i) (columnTransfers a c z t m θ j) =
      ∑ d : Fin ((allBids (fun i => a i z)).card - 1),
        if cutSelected (fun i => a i z) (delta t m) θ d then util (a i) (columnCut a c z t m d j) else 0 := by
  unfold util columnTransfers
  simp only [Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : cutSelected (fun i => a i z) (delta t m) θ d <;> simp [hd]

theorem columnTransfers_ef {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c z : G) {t : ℕ} {m θ : ℝ}
    (ht : 1 ≤ t) (hm : 0 < m) (hc : ∀ i, a i c = 1) (ha : ∀ i, 0 ≤ a i z) :
    EF a (columnTransfers a c z t m θ) := by
  intro i j
  rw [columnTransfers_value, columnTransfers_value]
  apply Finset.sum_le_sum
  intro d _
  split_ifs
  · exact columnCut_ef a c z ht hm hc ha d i j
  · exact le_rfl

theorem columnTransfers_margin {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c z : G) {t : ℕ} {m θ e : ℝ}
    (ht : 1 ≤ t) (hm : 0 < m) (hc : ∀ i, a i c = 1) (ha : ∀ i, 0 ≤ a i z)
    (i j : A) (hchange : shiftedLabel (delta t m) θ (a i z) ≠ shiftedLabel (delta t m) θ (a j z))
    (he : e < 2 * delta t m ∨ e ≤ |a i z - a j z|) :
    separation t m + slope t m * e <
      util (a i) (columnTransfers a c z t m θ i) -
        util (a i) (columnTransfers a c z t m θ j) := by
  classical
  obtain ⟨d₀, hcut, hmargin⟩ := columnCut_separates_with_margin a c z ht hm hc ha i j hchange he
  let gain (d : Fin ((allBids (fun i => a i z)).card - 1)) :=
    if cutSelected (fun i => a i z) (delta t m) θ d
      then util (a i) (columnCut a c z t m d i) - util (a i) (columnCut a c z t m d j) else 0
  have hnonneg (d : Fin ((allBids (fun i => a i z)).card - 1)) : 0 ≤ gain d := by
    dsimp [gain]
    split_ifs
    · exact le_rfl
    · exact sub_nonneg.mpr (columnCut_ef a c z ht hm hc ha d i j)
  have hsum := Finset.single_le_sum (fun d _ => hnonneg d) (Finset.mem_univ d₀)
  have hd₀ : cutSelected (fun i => a i z) (delta t m) θ d₀ := hcut
  have hgain : gain d₀ = util (a i) (columnCut a c z t m d₀ i) -
      util (a i) (columnCut a c z t m d₀ j) := by
    dsimp only [gain]
    exact ite_eq_left hd₀
  have htotal : (∑ d, gain d) =
      util (a i) (columnTransfers a c z t m θ i) - util (a i) (columnTransfers a c z t m θ j) := by
    rw [columnTransfers_value, columnTransfers_value, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    dsimp [gain]
    split_ifs <;> simp
  rw [hgain, htotal] at hsum
  exact hmargin.trans_le hsum

theorem same_label_cut_side {δ θ l u x y : ℝ} (hδ : 0 < δ) (hlu : l < u)
    (hcut : shiftedLabel δ θ l ≠ shiftedLabel δ θ u)
    (hlabel : shiftedLabel δ θ x = shiftedLabel δ θ y)
    (hx : x ≤ l ∨ u ≤ x) (hy : y ≤ l ∨ u ≤ y) : (u ≤ x ↔ u ≤ y) := by
  have hmono := shiftedLabel_monotone (θ := θ) hδ
  have hlt : shiftedLabel δ θ l < shiftedLabel δ θ u := lt_of_le_of_ne (hmono hlu.le) hcut
  constructor
  · intro hux
    by_contra huy
    have hyl := hy.resolve_right huy
    have hu := hmono hux
    have hl := hmono hyl
    rw [hlabel] at hu
    omega
  · intro huy
    by_contra hux
    have hxl := hx.resolve_right hux
    have hu := hmono huy
    have hl := hmono hxl
    rw [hlabel] at hl
    omega

end FullSupport

end FairInventories
