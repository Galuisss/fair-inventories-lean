import FairInventories.Basic

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G]

def EFXWithin (v : A → G → ℝ) (x : A → G → ℕ) (C : Set A) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ z, 0 < x b z → util (v a) (x b) - v a z ≤ util (v a) (x a)

omit [Fintype A] in
theorem util_eq_on_positive_support (v w : G → ℝ) (x : G → ℕ)
    (he : ∀ z, 0 < x z → v z = w z) : util v x = util w x := by
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : 0 < x z
  · rw [he z hz]
  · have hzero : x z = 0 := by omega
    simp [hzero]

omit [Fintype A] in
theorem efxWithin_of_gap {v : A → G → ℝ} {x : A → G → ℕ} {C : Set A} (h : A → ℝ)
    (hgap : ∀ a ∈ C, ∀ b ∈ C, util (v a) (x b) - util (v a) (x a) ≤ h a)
    (hprice : ∀ a ∈ C, ∀ b ∈ C, ∀ z, 0 < x b z → h a ≤ v a z) : EFXWithin v x C := by
  intro a ha b hb z hz
  have hg := hgap a ha b hb
  have hp := hprice a ha b hb z hz
  linarith

omit [Fintype A] in
theorem gap_le_of_cheapest_present {v : A → G → ℝ} {x : A → G → ℕ}
    {C : Set A} {h : G} (he : EFXWithin v x C) (hh : ∀ b ∈ C, 0 < x b h) :
    ∀ a ∈ C, ∀ b ∈ C, util (v a) (x b) - util (v a) (x a) ≤ v a h := by
  intro a ha b hb
  have := he a ha b hb h (hh b hb)
  linarith

omit [Fintype A] in
/-- Common positive additions in a projected class preserve every deletion test,
including deletions of old goods that an observer values at zero. -/
theorem common_positive_additions {v : A → G → ℝ} {x : A → G → ℕ}
    {C : Set A} {h : G} {r : G → ℕ} (he : EFXWithin v x C)
    (hgap : ∀ a ∈ C, ∀ b ∈ C,
      util (v a) (x b) - util (v a) (x a) ≤ v a h)
    (hr : ∀ a ∈ C, ∀ z, 0 < r z → v a h ≤ v a z) :
    EFXWithin v (fun a => x a + r) C := by
  intro a ha b hb z hz
  simp only [util_add]
  by_cases hx : 0 < x b z
  · have := he a ha b hb z hx
    linarith
  · have hrz : 0 < r z := by
      change 0 < x b z + r z at hz
      omega
    have h1 := hgap a ha b hb
    have h2 := hr a ha z hrz
    linarith

omit [Fintype A] in
theorem common_additions_preserve_gap {v : A → G → ℝ} {x : A → G → ℕ}
    {C : Set A} {h : G} {r : G → ℕ}
    (hgap : ∀ a ∈ C, ∀ b ∈ C,
      util (v a) (x b) - util (v a) (x a) ≤ v a h) :
    ∀ a ∈ C, ∀ b ∈ C,
      util (v a) (x b + r) - util (v a) (x a + r) ≤ v a h := by
  intro a ha b hb
  simpa only [util_add, add_sub_add_right_eq_sub] using hgap a ha b hb

noncomputable def positiveRounds (v : A → G → ℝ) (r : G → ℕ) : A → G → ℕ :=
  fun a z => if 0 < v a z then r z else 0

omit [Fintype A] in
/-- Full rounds among each type's positive valuers are weakly EF. -/
theorem positiveRounds_ef {v : A → G → ℝ} (hv : ∀ a z, 0 ≤ v a z) (r : G → ℕ) :
    EF v (positiveRounds v r) := by
  classical
  intro a b
  apply Finset.sum_le_sum
  intro z _
  by_cases h : 0 < v a z
  · simp only [positiveRounds, ite_eq_left h]
    split_ifs
    · exact le_rfl
    · simp only [CharP.cast_eq_zero, mul_zero]
      positivity
  · have hz : v a z = 0 := le_antisymm (not_lt.mp h) (hv a z)
    simp [hz]

omit [Fintype G] in
theorem positiveRounds_complete (v : A → G → ℝ) (r : G → ℕ) :
    Complete (positiveRounds v r)
      (fun z => Fintype.card {a : A // 0 < v a z} * r z) := by
  classical
  intro z
  simp [positiveRounds, Fintype.card_subtype, Finset.sum_ite, Finset.sum_const]

omit [Fintype A] in
theorem efx_of_partition {v : A → G → ℝ} {x : A → G → ℕ} {P Z : Set A}
    (hv : ∀ a z, 0 ≤ v a z) (hcover : ∀ a, a ∈ P ∨ a ∈ Z)
    (hP : EFXWithin v x P) (hZ : EFXWithin v x Z)
    (hPZ : ∀ a ∈ P, ∀ b ∈ Z, util (v a) (x b) ≤ util (v a) (x a))
    (hZP : ∀ a ∈ Z, ∀ b ∈ P, util (v a) (x b) ≤ util (v a) (x a)) :
    EFX v x := by
  intro a b z hz
  rcases hcover a with ha | ha <;> rcases hcover b with hb | hb
  · exact hP a ha b hb z hz
  · exact (sub_le_self _ (hv a z)).trans (hPZ a ha b hb)
  · exact (sub_le_self _ (hv a z)).trans (hZP a ha b hb)
  · exact hZ a ha b hb z hz

omit [Fintype A] in
theorem util_eq_of_zero_support {v : G → ℝ} {r : G → ℕ}
    (hr : ∀ z, 0 < r z → v z = 0) : util v r = 0 := by
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : 0 < r z
  · simp [hr z hz]
  · have : r z = 0 := by omega
    simp [this]

omit [Fintype A] in
theorem zero_goods_to_unenvied [DecidableEq A] {v : A → G → ℝ}
    {x : A → G → ℕ} {C : Set A} {w : A} {r : G → ℕ}
    (he : EFXWithin v x C)
    (hr : ∀ a ∈ C, ∀ z, 0 < r z → v a z = 0)
    (hw : ∀ a ∈ C, util (v a) (x w) ≤ util (v a) (x a)) :
    EFXWithin v (fun a => if a = w then x a + r else x a) C := by
  intro a ha b hb z hz
  have hutil (j : A) :
      util (v a) (if j = w then x j + r else x j) = util (v a) (x j) := by
    split_ifs
    · rw [util_add, util_eq_of_zero_support (hr a ha), add_zero]
    · rfl
  rw [hutil b, hutil a]
  by_cases hbold : 0 < x b z
  · exact he a ha b hb z hbold
  · have hbw : b = w := by
      by_contra hne
      simp only [ite_eq_right hne] at hz
      omega
    have hrz : 0 < r z := by
      simp only [ite_eq_left hbw, Pi.add_apply] at hz
      omega
    rw [hr a ha z hrz, sub_zero, hbw]
    exact hw a ha

end FairInventories
