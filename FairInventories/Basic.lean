import Mathlib

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G]

def util (v : G → ℝ) (b : G → ℕ) : ℝ := ∑ z, v z * b z

def Complete (x : A → G → ℕ) (k : G → ℕ) : Prop := ∀ z, ∑ a, x a z = k z

def EF (v : A → G → ℝ) (x : A → G → ℕ) : Prop :=
  ∀ a b, util (v a) (x b) ≤ util (v a) (x a)

def EFX (v : A → G → ℝ) (x : A → G → ℕ) : Prop :=
  ∀ a b z, 0 < x b z → util (v a) (x b) - v a z ≤ util (v a) (x a)

def FeasibleEF (v : A → G → ℝ) (k : G → ℕ) : Prop := ∃ x, Complete x k ∧ EF v x

def FeasibleEFX (v : A → G → ℝ) (k : G → ℕ) : Prop := ∃ x, Complete x k ∧ EFX v x

def Sufficient (P : (G → ℕ) → Prop) (H : Set G) : Prop :=
  ∃ M : ℕ, ∀ k, (∀ z ∈ H, M ≤ k z) → P k

@[simp] theorem util_zero (v : G → ℝ) : util v 0 = 0 := by simp [util]

theorem util_add (v : G → ℝ) (x y : G → ℕ) :
    util v (x + y) = util v x + util v y := by
  simp [util, mul_add, Finset.sum_add_distrib]

theorem feasibleEF_zero (v : A → G → ℝ) : FeasibleEF v 0 := by
  exact ⟨0, by simp [Complete], fun _ _ => le_rfl⟩

theorem feasibleEF_rounds (v : A → G → ℝ) {k : G → ℕ} (h : FeasibleEF v k) (r : G → ℕ) :
    FeasibleEF v (fun z => k z + Fintype.card A * r z) := by
  obtain ⟨x, hx, he⟩ := h
  refine ⟨fun a => x a + r, ?_, ?_⟩
  · intro z
    simp [Pi.add_apply, Finset.sum_add_distrib, hx z]
  · intro a b
    simpa only [util_add, add_le_add_iff_right] using (he a b)

end FairInventories
