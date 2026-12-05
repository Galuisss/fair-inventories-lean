import FairInventories.FixedTypeFinish
import FairInventories.MixedPositivePool

namespace FairInventories.FixedType

variable {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]

noncomputable def menuBound (T σ : ℝ) := ⌈Real.sqrt 2 * (T+1)/σ⌉₊
noncomputable def R (n b : ℕ) (σ : ℝ) := ⌈64*(n : ℝ)*(n+b)/σ⌉₊

theorem reference_budget (n b : ℕ) (hn : 0 < n) (hb : 0 < b) {σ : ℝ} (hs : 0 < σ) (hs1 : σ ≤ 1) :
    n*(2*menuBound (b+1) σ + b + 2*menuBound (2*((n:ℝ)+b)) σ) + n*(n+b) ≤ R n b σ := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have sq : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have cap (T : ℝ) (hT : 0 ≤ T) : (menuBound T σ : ℝ)*σ ≤ 2*(T+1)+1 := by
    have hh := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
      (show 0 ≤ Real.sqrt 2*(T+1)/σ by positivity)) hs
    rw [add_mul,div_mul_cancel₀ _ hs.ne',one_mul] at hh
    unfold menuBound
    linarith [mul_le_mul_of_nonneg_right sq (show 0 ≤ T+1 by linarith)]
  have a := cap (b+1) (by positivity)
  have b' := cap (2*((n:ℝ)+b)) (by positivity)
  have hbound : (2*(menuBound (b+1) σ:ℝ) + b + 2*menuBound (2*((n:ℝ)+b)) σ + (n+b))*σ ≤ 64*(n+b) := by
    nlinarith [mul_le_mul_of_nonneg_left hs1 (show 0 ≤ (n:ℝ)+2*b by positivity)]
  apply (Nat.cast_le (α := ℝ)).mp
  apply le_trans _ (Nat.le_ceil _)
  push_cast
  apply (le_div_iff₀ hs).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hbound (by positivity : (0:ℝ) ≤ n)]

/-- Replace all selected common denominations by their value in unit g. -/
def merge (C : Finset G) (m : G → ℕ) (g : G) (b : G → ℕ) (z : G) :=
  if z = g then ∑ j ∈ C,m j*b j else if z ∈ C then 0 else b z

theorem merge_value (C : Finset G) (m : G → ℕ) {g : G} (hg : g ∈ C) (v : G → ℝ)
    (he : ∀ z ∈ C, v z = m z * v g) (b : G → ℕ) :
    util v (merge C m g b) = util v b := by
  classical
  let inside : G → ℝ := fun j => v g * (m j * b j : ℕ)
  have eqsum : (∑ j ∈ C,inside j) = ∑ j ∈ C,v j * b j := by
    apply Finset.sum_congr rfl; intro j hj
    change v g * (m j * b j : ℕ) = _; rw [Nat.cast_mul,he j hj]; ring
  have hinner : (∑ j ∈ C, v j * merge C m g b j) = ∑ j ∈ C,inside j := by
    rw [Finset.sum_eq_single g]
    · simp [merge,inside,Finset.mul_sum]
    · intro j hj hjg; simp [merge,hj,hjg]
    · simp [hg]
  have houter : (∑ j ∈ Cᶜ, v j * merge C m g b j) = ∑ j ∈ Cᶜ,v j*b j := by
    apply Finset.sum_congr rfl; intro j hj
    have hnot := Finset.mem_compl.mp hj
    simp [merge,hnot,show j ≠ g from fun h => hnot (h ▸ hg)]
  unfold util
  rw [← Finset.sum_add_sum_compl C (fun j => v j * merge C m g b j),hinner,houter,eqsum,
    Finset.sum_add_sum_compl]

end FairInventories.FixedType
