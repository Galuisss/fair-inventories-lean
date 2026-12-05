import FairInventories.FullCorrections

namespace FairInventories.FullSupport

noncomputable def correctionMatrix {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (h : A → ℝ) (S : Finset G) (i : A) (z : G) : ℝ :=
  if z ∈ correctionTypes a h S then a i z / h i - 1 else 0

noncomputable def matrixError {A G : Type*} [Fintype A] [Nonempty A]
    (d : A → G → ℝ) (z : G) : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i => |d i z|)

noncomputable def restrictTrade {A G : Type*} [DecidableEq G]
    (Z : Finset G) (trade : A → G → ℤ) (i : A) (z : G) : ℤ := if z ∈ Z then trade i z else 0

theorem restrictTrade_sum {A G : Type*} [Fintype A] [DecidableEq G]
    (Z : Finset G) (trade : A → G → ℤ) (z : G) :
    (∑ i, restrictTrade Z trade i z) = if z ∈ Z then ∑ i, trade i z else 0 := by
  by_cases hz : z ∈ Z <;> simp [restrictTrade, hz]

theorem restrictTrade_bound {A G : Type*} [DecidableEq G]
    (Z : Finset G) (trade : A → G → ℤ) {B : ℤ} (hB : 0 ≤ B) (ht : ∀ i z, |trade i z| ≤ B) :
    ∀ i z, |restrictTrade Z trade i z| ≤ B := by
  intro i z
  by_cases hz : z ∈ Z
  · simpa [restrictTrade, hz] using ht i z
  · simp [restrictTrade, hz, hB]

theorem restrictTrade_effect {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (h : A → ℝ) (S : Finset G) (trade : A → G → ℤ) (i j : A) :
    (∑ z, (a i z / h i - 1) * ((restrictTrade (correctionTypes a h S) trade j z : ℝ) -
      (restrictTrade (correctionTypes a h S) trade i z : ℝ))) =
      ∑ z, correctionMatrix a h S i z * ((trade j z : ℝ) - (trade i z : ℝ)) := by
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : z ∈ correctionTypes a h S <;> simp [restrictTrade, correctionMatrix, hz]

theorem correctionMatrix_error_sum {A G : Type*} [Fintype A] [Nonempty A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (h : A → ℝ) (S : Finset G) {t : ℕ} {m : ℝ}
    (ht : 1 ≤ t) (hm : 0 < m) (hcard : Fintype.card G ≤ t) (hh : ∀ i, m ≤ h i)
    (hspan : ∀ i j z, z ∈ S → |a i z - a j z| ≤ delta t m)
    (hpay : ∀ i j, |h i - h j| ≤ delta t m)
    (hcheap : ∀ i z, z ∈ S → 0 < a i z → h i - 2 * delta t m ≤ a i z)
    (hsupport : ∀ i j z, z ∈ S → (0 < a i z ↔ 0 < a j z)) :
    (∑ z, matrixError (correctionMatrix a h S) z) ≤ 1 / 64 := by
  classical
  let a' (i : A) (z : G) := if z ∈ correctionTypes a h S then a i z else h i
  have hp (i : A) : 0 < h i := hm.trans_le (hh i)
  have hd := delta_pos ht hm
  have hnear (i : A) (z : G) : |a' i z - h i| ≤ 2 * delta t m := by
    dsimp [a']
    by_cases hz : z ∈ correctionTypes a h S
    · rw [ite_eq_left hz]
      obtain ⟨hzS, hunder⟩ := Finset.mem_filter.mp hz
      exact near_cheapest_prices a h (S : Set G) hspan hpay hcheap hsupport hzS hunder i
    · simp only [ite_eq_right hz, sub_self, abs_zero]
      positivity
  have heq (i : A) (z : G) : a' i z / h i - 1 = correctionMatrix a h S i z := by
    by_cases hz : z ∈ correctionTypes a h S <;> simp [a', correctionMatrix, hz, (hp i).ne']
  have hs := sum_max_relative_error a' h ht hm hcard hh hnear
  simpa only [maxRelativeError, matrixError, heq] using hs

theorem correctionMatrix_le_error {A G : Type*} [Fintype A] [Nonempty A]
    (d : A → G → ℝ) (i : A) (z : G) : |d i z| ≤ matrixError d z :=
  Finset.le_sup' (fun j => |d j z|) (Finset.mem_univ i)

theorem correctionMatrix_minimum_price {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (h : A → ℝ) (S : Finset G) (hh : ∀ i, 0 < h i)
    (i : A) {z : G} (hz : z ∈ S) (hp : 0 < a i z) :
    h i * (1 - deviation (correctionMatrix a h S) i) ≤ a i z := by
  classical
  by_cases hZ : z ∈ correctionTypes a h S
  · have hterm : |a i z / h i - 1| ≤ deviation (correctionMatrix a h S) i := by
      have hs := Finset.single_le_sum (f := fun zz : G => |correctionMatrix a h S i zz|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ z)
      simpa only [deviation, correctionMatrix, ite_eq_left hZ] using hs
    have hlow := neg_le_abs (a i z / h i - 1)
    have hratio : 1 - deviation (correctionMatrix a h S) i ≤ a i z / h i := by linarith
    have := (le_div_iff₀ (hh i)).mp hratio
    nlinarith
  · have hprice : h i ≤ a i z := by
      by_contra hn
      exact hZ (Finset.mem_filter.mpr ⟨hz, i, hp, lt_of_not_ge hn⟩)
    have he := deviation_nonneg (correctionMatrix a h S) i
    have hmul := mul_nonneg (hh i).le he
    nlinarith

end FairInventories.FullSupport
