import FairInventories.EffectiveSeparation

namespace FairInventories
namespace EffectiveBasis

open scoped BigOperators
open StableEF

variable {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]

def projectProfile (v : A → G → ℝ) (H : Finset G) : A → G → ℝ :=
  fun a z => if z ∈ H then v a z else 0

def restrictBundle (H : Finset G) (x : G → ℤ) : G → ℤ :=
  fun z => if z ∈ H then x z else 0

theorem intUtil_project_restrict (v : A → G → ℝ) (H : Finset G) (a : A) (x : G → ℤ) :
    intUtil (v a) (restrictBundle H x) = intUtil (projectProfile v H a) x := by
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : z ∈ H <;> simp [restrictBundle, projectProfile, hz]

theorem intUtil_project_twice (v : A → G → ℝ) (H : Finset G) (a : A) (x : G → ℤ) :
    intUtil (projectProfile v H a) (restrictBundle H x) = intUtil (projectProfile v H a) x := by
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : z ∈ H <;> simp [restrictBundle, projectProfile, hz]

/-- The comparisons imposed in the signed local EF test. -/
def LocalSignedEF (v : A → G → ℝ) (H : Finset G) (x : A → G → ℤ) : Prop :=
  ∀ a b, (valuationGroupOf (projectProfile v H) a = valuationGroupOf (projectProfile v H) b ∨
      projectProfile v H a = 0) → intUtil (v a) (x b) ≤ intUtil (v a) (x a)

theorem scale_signed_repair (v : A → G → ℝ) (x d : A → G → ℤ)
    (hd : SignedEF v d)
    (hstrict : ∀ a b, intUtil (v a) (x a) < intUtil (v a) (x b) →
      intUtil (v a) (d b) < intUtil (v a) (d a)) :
    ∃ L : ℕ, SignedEF v (fun a z => x a z + (L : ℤ) * d a z) := by
  let c : A → A → ℕ := fun a b => ⌈(intUtil (v a) (x b) - intUtil (v a) (x a)) /
    (intUtil (v a) (d a) - intUtil (v a) (d b))⌉₊
  let L := ∑ a, ∑ b, c a b
  refine ⟨L, fun a b => ?_⟩
  have hc : c a b ≤ L :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, c a b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
  change intUtil (v a) (x b + fun z => (L : ℤ) * d b z) ≤
    intUtil (v a) (x a + fun z => (L : ℤ) * d a z)
  simp only [intUtil_add, intUtil_mul, Int.cast_natCast]
  by_cases hx : intUtil (v a) (x b) ≤ intUtil (v a) (x a)
  · exact add_le_add hx (mul_le_mul_of_nonneg_left (hd a b) (Nat.cast_nonneg _))
  · have hgap : 0 < intUtil (v a) (d a) - intUtil (v a) (d b) :=
      sub_pos.mpr (hstrict a b (lt_of_not_ge hx))
    have hceil : (intUtil (v a) (x b) - intUtil (v a) (x a)) /
        (intUtil (v a) (d a) - intUtil (v a) (d b)) ≤ (c a b : ℝ) := Nat.le_ceil _
    have hLc : (c a b : ℝ) ≤ L := by exact_mod_cast hc
    have hg := (div_le_iff₀ hgap).mp (hceil.trans hLc)
    nlinarith

/-- Signed local comparisons can be repaired without changing totals or outside bundles. -/
theorem local_signed_repair (v : A → G → ℝ) [Nonempty A] (H : Finset G)
    (x : A → G → ℤ) (hx : LocalSignedEF v H x) :
    ∃ y : A → G → ℤ, SignedEF v y ∧
      (∀ z, ∑ a, y a z = ∑ a, x a z) ∧
      ∀ a z, z ∉ H → y a z = x a z := by
  classical
  let p := projectProfile v H
  let f := valuationGroupOf p
  let w := valuationGroupRow p
  obtain ⟨menu, hmenu, hstrict⟩ := exists_strict_group_menu w (valuationGroup_distinct p)
  let b : A → G → ℤ := fun a => restrictBundle H (menu (f a))
  have hbutil : ∀ a c, intUtil (v a) (b c) = intUtil (p a) (menu (f c)) := by
    intro a c
    exact intUtil_project_restrict v H a _
  have hbEF : SignedEF v b := by
    intro a c
    obtain ⟨r, hr, hscale⟩ := intUtil_scaled (valuationGroup_represents p) a
    rw [hbutil, hbutil, hscale, hscale]
    exact mul_le_mul_of_nonneg_left (hmenu (f a) (f c)) hr.le
  have hbstrict : ∀ a c, f a ≠ f c → p a ≠ 0 → intUtil (v a) (b c) < intUtil (v a) (b a) := by
    intro a c hac hpa
    obtain ⟨r, hr, hscale⟩ := intUtil_scaled (valuationGroup_represents p) a
    have hw : w (f a) ≠ 0 := by
      intro hw0
      obtain ⟨s, hs, hrow⟩ := valuationGroup_represents p a
      apply hpa
      ext z
      rw [hrow z]
      have hz0 : valuationGroupRow p (valuationGroupOf p a) z = 0 := congrFun hw0 z
      simp [hz0]
    have hm := hstrict (f a) (f c) hac hw
    rw [hbutil, hbutil, hscale, hscale]
    exact mul_lt_mul_of_pos_left (by linarith) hr
  let total : G → ℤ := fun z => ∑ a, b a z
  let n : ℕ := Fintype.card A
  let d : A → G → ℤ := fun a z => (n : ℤ) * b a z - total z
  have hdutil : ∀ a c, intUtil (v a) (d c) = (n : ℝ) * intUtil (v a) (b c) - intUtil (v a) total := by
    intro a c
    change intUtil (v a) ((fun z => (n : ℤ) * b c z) - total) = _
    simp only [intUtil_sub, intUtil_mul, Int.cast_natCast]
  have hdEF : SignedEF v d := by
    intro a c
    simp only [hdutil, sub_le_sub_iff_right]
    exact mul_le_mul_of_nonneg_left (hbEF a c) (Nat.cast_nonneg _)
  have hdstrict : ∀ a c, intUtil (v a) (x a) < intUtil (v a) (x c) →
      intUtil (v a) (d c) < intUtil (v a) (d a) := by
    intro a c hac
    have hf : f a ≠ f c := by intro hf; exact hac.not_ge (hx a c (Or.inl hf))
    have hp : p a ≠ 0 := by intro hp; exact hac.not_ge (hx a c (Or.inr hp))
    simp only [hdutil, sub_lt_sub_iff_right]
    exact mul_lt_mul_of_pos_left (hbstrict a c hf hp) (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A))
  obtain ⟨L, hL⟩ := scale_signed_repair v x d hdEF hdstrict
  refine ⟨fun a z => x a z + (L : ℤ) * d a z, hL, ?_, ?_⟩
  · intro z
    have hdt : (∑ a, d a z) = 0 := by
      simp only [d, total, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, n]
      ring
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hdt, mul_zero, add_zero]
  · intro a z hz
    have hb0 : ∀ a, b a z = 0 := fun a => by simp [b, restrictBundle, hz]
    simp [d, total, hb0]

end EffectiveBasis
end FairInventories
