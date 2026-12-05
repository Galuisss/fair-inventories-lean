import FairInventories.FullPayment
import FairInventories.FullSignedSettlement

namespace FairInventories.FullSupport

noncomputable def correctionTypes {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (h : A → ℝ) (S : Finset G) : Finset G := by
  classical
  exact S.filter fun z => ∃ i, 0 < a i z ∧ a i z < h i

noncomputable def correctionBid {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (h : A → ℝ) (S : Finset G) (i : A) (z : correctionTypes a h S) : ℝ :=
  a i z / h i - 1

noncomputable def correctionError {A G : Type*} [Fintype A] [Nonempty A] [DecidableEq G]
    (a : A → G → ℝ) (h : A → ℝ) (S : Finset G) (z : correctionTypes a h S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |correctionBid a h S i z|)

theorem correctionBid_le_error {A G : Type*} [Fintype A] [Nonempty A] [DecidableEq G]
    (a : A → G → ℝ) (h : A → ℝ) (S : Finset G) (i : A) (z : correctionTypes a h S) :
    |correctionBid a h S i z| ≤ correctionError a h S z := by
  exact Finset.le_sup' (fun j => |correctionBid a h S j z|) (Finset.mem_univ i)

theorem correctionTypes_positive {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (h : A → ℝ) (S : Finset G)
    (hsupport : ∀ i j z, z ∈ S → (0 < a i z ↔ 0 < a j z)) :
    ∀ i (z : correctionTypes a h S), 0 < a i z := by
  intro i z
  obtain ⟨hz, j, hj, _⟩ := Finset.mem_filter.mp z.property
  exact (hsupport i j z hz).mpr hj

theorem correction_error_sum {A G : Type*} [Fintype A] [Nonempty A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (h : A → ℝ) (S : Finset G) {t : ℕ} {m : ℝ}
    (ht : 1 ≤ t) (hm : 0 < m) (hcard : Fintype.card G ≤ t) (hh : ∀ i, m ≤ h i)
    (hspan : ∀ i j z, z ∈ S → |a i z - a j z| ≤ delta t m)
    (hpay : ∀ i j, |h i - h j| ≤ delta t m)
    (hcheap : ∀ i z, z ∈ S → 0 < a i z → h i - 2 * delta t m ≤ a i z)
    (hsupport : ∀ i j z, z ∈ S → (0 < a i z ↔ 0 < a j z)) :
    (∑ z : correctionTypes a h S, correctionError a h S z) ≤ 1 / 64 := by
  classical
  have hnear (i : A) (z : correctionTypes a h S) : |a i z - h i| ≤ 2 * delta t m := by
    obtain ⟨hz, hunder⟩ := Finset.mem_filter.mp z.property
    exact near_cheapest_prices a h (S : Set G) hspan hpay hcheap hsupport hz hunder i
  have hZcard : Fintype.card (correctionTypes a h S) ≤ t := by
    exact (Fintype.card_le_of_injective (fun z : correctionTypes a h S => (z : G))
      Subtype.val_injective).trans hcard
  simpa only [maxRelativeError, correctionError, correctionBid] using
    sum_max_relative_error (fun (i : A) (z : correctionTypes a h S) => a i z) h ht hm hZcard hh hnear

theorem correction_minimum_price {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (h : A → ℝ) (S : Finset G) (hh : ∀ i, 0 < h i)
    (i : A) {z : G} (hz : z ∈ S) (hp : 0 < a i z) :
    h i * (1 - deviation (correctionBid a h S) i) ≤ a i z := by
  classical
  by_cases hZ : z ∈ correctionTypes a h S
  · have hterm : |a i z / h i - 1| ≤ deviation (correctionBid a h S) i := by
      exact Finset.single_le_sum (f := fun zz : correctionTypes a h S => |correctionBid a h S i zz|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ (⟨z,hZ⟩ : correctionTypes a h S))
    have hlow := neg_le_abs (a i z / h i - 1)
    have hratio : 1 - deviation (correctionBid a h S) i ≤ a i z / h i := by linarith
    have := (le_div_iff₀ (hh i)).mp hratio
    nlinarith
  · have hprice : h i ≤ a i z := by
      by_contra h
      apply hZ
      exact Finset.mem_filter.mpr ⟨hz, i, hp, lt_of_not_ge h⟩
    have he := deviation_nonneg (correctionBid a h S) i
    have hmul := mul_nonneg (hh i).le he
    nlinarith

theorem payment_not_correction {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (b : G) (S : Finset G) : b ∉ correctionTypes a (fun i => a i b) S := by
  classical
  simp [correctionTypes]

theorem coin_not_correction {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (h : A → ℝ) (S : Finset G) (c : G)
    (hc : ∀ i, a i c = 1) (hh : ∀ i, h i ≤ 1) : c ∉ correctionTypes a h S := by
  classical
  intro hcZ
  obtain ⟨_, i, _, hi⟩ := Finset.mem_filter.mp hcZ
  rw [hc i] at hi
  linarith [hh i]

end FairInventories.FullSupport
