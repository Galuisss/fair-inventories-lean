import FairInventories.StableLattice
import FairInventories.StableGeometry

namespace FairInventories
namespace StableEF

open scoped BigOperators
open InnerProductGeometry

variable {G I : Type*} [Fintype G] [Fintype I]

/-- Envy-freeness for signed integer increments indexed by valuation groups. -/
def SignedEF (w : I → G → ℝ) (b : I → G → ℤ) : Prop :=
  ∀ i j, intUtil (w i) (b j) ≤ intUtil (w i) (b i)

/-- A lower bound on distinct nonzero group directions. -/
def AngleSeparated (w : I → G → ℝ) (δ : ℝ) : Prop :=
  ∀ i j, i ≠ j → w i ≠ 0 → w j ≠ 0 →
    δ ≤ angle (WithLp.toLp 2 (w i)) (WithLp.toLp 2 (w j))

/-- Integer offers in one common coset, all safe for an anchor group. -/
theorem exists_grid_offer (w : I → G → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hsep : AngleSeparated w δ) (i j : I) (hij : i ≠ j)
    (s : ℕ) (hs : 0 < s) (ζ : G → ℤ) :
    ∃ y : G → ℤ,
      (∀ z, (s : ℤ) ∣ y z - ζ z) ∧
      intUtil (w j) y ≤ 0 ∧ 0 ≤ intUtil (w i) y ∧
      ∀ z, |(y z : ℝ)| ≤ s * (1 + 1 / Real.sin (min δ (Real.pi / 2))) := by
  let σ := Real.sin (min δ (Real.pi / 2))
  have hx : ∃ x : G → ℝ, w j ⬝ᵥ x ≤ 0 ∧ w i ⬝ᵥ x = (s : ℝ) * ‖w i‖ ∧
      ∀ z, |x z| ≤ s / σ := by
    by_cases hwi : w i = 0
    · refine ⟨0, by simp, by simp [hwi], ?_⟩
      intro z
      have hσ : 0 < σ := Real.sin_pos_of_pos_of_lt_pi
        (lt_min hδ Real.pi_div_two_pos)
        ((min_le_right δ (Real.pi / 2)).trans_lt (by linarith [Real.pi_pos]))
      simpa using div_nonneg (Nat.cast_nonneg s) hσ.le
    · exact exists_real_offer (w i) (w j) δ hδ (fun hwj => hsep i j hij hwi hwj) s
  obtain ⟨x, hex, hax, hxb⟩ := hx
  obtain ⟨y, hmod, hey, hay, hbound⟩ := exists_grid_rounding (w i) (w j) x ζ s hs 0
    (s / σ) ‖w i‖ hex hxb
    (fun z => by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (w i) z)
    (norm_nonneg _)
  refine ⟨y, hmod, hey, ?_, ?_⟩
  · change 0 ≤ w i ⬝ᵥ (fun z => (y z : ℝ))
    rw [hax] at hay
    linarith
  · intro z
    calc
      |(y z : ℝ)| ≤ (s : ℝ) / σ + s := hbound z
      _ = (s : ℝ) * (1 + 1 / Real.sin (min δ (Real.pi / 2))) := by dsimp [σ]; ring

/-- The bounded anchor menu used for one congruence correction. -/
theorem exists_anchor_menu (w : I → G → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hsep : AngleSeparated w δ) (j : I) (s : ℕ) (hs : 0 < s) (ζ : G → ℤ) :
    ∃ b : I → G → ℤ,
      b j = 0 ∧
      (∀ i, i ≠ j → ∀ z, (s : ℤ) ∣ b i z - ζ z) ∧
      SignedEF w b ∧
      ∀ i z, |(b i z : ℝ)| ≤ s * (1 + 1 / Real.sin (min δ (Real.pi / 2))) := by
  classical
  let J := {i : I // i ≠ j}
  have ho : ∀ i : J, ∃ y : G → ℤ,
      (∀ z, (s : ℤ) ∣ y z - ζ z) ∧ intUtil (w j) y ≤ 0 ∧ 0 ≤ intUtil (w i) y ∧
      ∀ z, |(y z : ℝ)| ≤ s * (1 + 1 / Real.sin (min δ (Real.pi / 2))) :=
    fun i => exists_grid_offer w δ hδ hsep i j i.2 s hs ζ
  choose y hy using ho
  have hm : ∀ i : J, ∃ q : J, ∀ p : J, intUtil (w i) (y p) ≤ intUtil (w i) (y q) := by
    intro i
    letI : Nonempty J := ⟨i⟩
    exact Finite.exists_max _
  choose best hbest using hm
  let b : I → G → ℤ := fun i => if hi : i = j then 0 else y (best ⟨i, hi⟩)
  have hb0 : b j = 0 := by simp [b]
  have hbi : ∀ i (hi : i ≠ j), b i = y (best ⟨i, hi⟩) := by intro i hi; simp [b, hi]
  refine ⟨b, hb0, ?_, ?_, ?_⟩
  · intro i hi z
    rw [hbi i hi]
    exact (hy (best ⟨i, hi⟩)).1 z
  · intro i k
    by_cases hi : i = j
    · subst i
      rw [hb0, intUtil_zero]
      by_cases hk : k = j
      · subst k; simp [hb0]
      · rw [hbi k hk]; exact (hy (best ⟨k, hk⟩)).2.1
    · rw [hbi i hi]
      by_cases hk : k = j
      · subst k
        rw [hb0, intUtil_zero]
        exact (hy ⟨i, hi⟩).2.2.1 |>.trans (hbest ⟨i, hi⟩ ⟨i, hi⟩)
      · rw [hbi k hk]
        exact hbest ⟨i, hi⟩ (best ⟨k, hk⟩)
  · intro i z
    by_cases hi : i = j
    · subst i
      simp only [hb0, Pi.zero_apply, Int.cast_zero, abs_zero]
      have hsin : 0 < Real.sin (min δ (Real.pi / 2)) := Real.sin_pos_of_pos_of_lt_pi
        (lt_min hδ Real.pi_div_two_pos)
        ((min_le_right δ (Real.pi / 2)).trans_lt (by linarith [Real.pi_pos]))
      positivity
    · rw [hbi i hi]
      exact (hy (best ⟨i, hi⟩)).2.2.2 z

end StableEF
end FairInventories
