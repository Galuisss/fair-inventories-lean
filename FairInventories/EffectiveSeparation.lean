import FairInventories.StableGroups

namespace FairInventories
namespace EffectiveBasis

open scoped BigOperators
open StableEF

variable {G I : Type*} [Fintype G] [Fintype I]

theorem exists_strict_offer (w : I → G → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hsep : AngleSeparated w δ) (i j : I) (hij : i ≠ j) :
    ∃ y : G → ℤ, intUtil (w j) y ≤ 0 ∧ 0 ≤ intUtil (w i) y ∧
      (w i ≠ 0 → 1 ≤ intUtil (w i) y) := by
  by_cases hwi : w i = 0
  · exact ⟨0, by simp, by simp, fun h => (h hwi).elim⟩
  have hB : 0 < ‖w i‖ := norm_pos_iff.mpr hwi
  let m : ℕ := ⌈1 / ‖w i‖⌉₊
  obtain ⟨x, hex, hax, hxb⟩ := exists_real_offer (w i) (w j) δ hδ
    (fun hwj => hsep i j hij hwi hwj) (m + 1)
  obtain ⟨y, _, hey, hay, _⟩ := exists_grid_rounding (w i) (w j) x 0 1 (by omega) 0
    ((m + 1 : ℕ) / Real.sin (min δ (Real.pi / 2))) ‖w i‖ hex hxb
    (fun z => by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (w i) z) hB.le
  have hm : (1 : ℝ) ≤ m * ‖w i‖ := by
    have hceil : 1 / ‖w i‖ ≤ (m : ℝ) := Nat.le_ceil _
    exact (div_le_iff₀ hB).mp hceil
  have hy : 1 ≤ intUtil (w i) y := by
    rw [hax] at hay
    change (1 : ℝ) ≤ w i ⬝ᵥ (fun z => (y z : ℝ))
    push_cast at hay
    norm_num at hay
    linarith
  exact ⟨y, hey, le_trans (by norm_num) hy, fun _ => hy⟩

theorem exists_strict_anchor_menu (w : I → G → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hsep : AngleSeparated w δ) (j : I) :
    ∃ b : I → G → ℤ, b j = 0 ∧ SignedEF w b ∧
      ∀ i, i ≠ j → w i ≠ 0 → 1 ≤ intUtil (w i) (b i) := by
  classical
  let J := {i : I // i ≠ j}
  have ho : ∀ i : J, ∃ y : G → ℤ, intUtil (w j) y ≤ 0 ∧ 0 ≤ intUtil (w i) y ∧
      (w i ≠ 0 → 1 ≤ intUtil (w i) y) :=
    fun i => exists_strict_offer w δ hδ hsep i j i.2
  choose y hy using ho
  have hm : ∀ i : J, ∃ q : J, ∀ p : J, intUtil (w i) (y p) ≤ intUtil (w i) (y q) := by
    intro i
    letI : Nonempty J := ⟨i⟩
    exact Finite.exists_max _
  choose best hbest using hm
  let b : I → G → ℤ := fun i => if hi : i = j then 0 else y (best ⟨i, hi⟩)
  have hb0 : b j = 0 := by simp [b]
  have hbi : ∀ i (hi : i ≠ j), b i = y (best ⟨i, hi⟩) := by intro i hi; simp [b, hi]
  refine ⟨b, hb0, ?_, ?_⟩
  · intro i k
    by_cases hi : i = j
    · subst i
      rw [hb0, intUtil_zero]
      by_cases hk : k = j
      · subst k; simp [hb0]
      · rw [hbi k hk]; exact (hy (best ⟨k, hk⟩)).1
    · rw [hbi i hi]
      by_cases hk : k = j
      · subst k
        rw [hb0, intUtil_zero]
        exact (hy ⟨i, hi⟩).2.1 |>.trans (hbest ⟨i, hi⟩ ⟨i, hi⟩)
      · rw [hbi k hk]
        exact hbest ⟨i, hi⟩ (best ⟨k, hk⟩)
  · intro i hi hwi
    rw [hbi i hi]
    exact ((hy ⟨i, hi⟩).2.2 hwi).trans (hbest ⟨i, hi⟩ ⟨i, hi⟩)

/-- Strictly separate all distinct nonzero directions by one signed integer menu. -/
theorem exists_strict_group_menu (w : I → G → ℝ) (hw : DirectionDistinct w) :
    ∃ b : I → G → ℤ, SignedEF w b ∧
      ∀ i j, i ≠ j → w i ≠ 0 → intUtil (w i) (b j) + 1 ≤ intUtil (w i) (b i) := by
  classical
  obtain ⟨δ, hδ, hsep⟩ := exists_angle_separation w hw
  choose menu hm0 hmEF hmpos using fun j => exists_strict_anchor_menu w δ hδ hsep j
  let b : I → G → ℤ := fun i => ∑ j, menu j i
  have hutil : ∀ i j, intUtil (w i) (b j) = ∑ r, intUtil (w i) (menu r j) := by
    intro i j
    simp only [intUtil, b, Finset.sum_apply, Int.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  refine ⟨b, ?_, ?_⟩
  · intro i j
    simp only [hutil]
    exact Finset.sum_le_sum fun r _ => hmEF r i j
  · intro i j hij hwi
    have hgap : 1 ≤ ∑ r, (intUtil (w i) (menu r i) - intUtil (w i) (menu r j)) := by
      have hs : intUtil (w i) (menu j i) - intUtil (w i) (menu j j) ≤
          ∑ r, (intUtil (w i) (menu r i) - intUtil (w i) (menu r j)) :=
        Finset.single_le_sum (fun r _ => sub_nonneg.mpr (hmEF r i j)) (Finset.mem_univ j)
      have hh := hmpos j i hij hwi
      rw [hm0 j, intUtil_zero, sub_zero] at hs
      exact hh.trans hs
    rw [Finset.sum_sub_distrib, ← hutil, ← hutil] at hgap
    linarith

end EffectiveBasis
end FairInventories
