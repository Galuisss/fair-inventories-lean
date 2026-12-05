import FairInventories.EffectiveLocalSlice

namespace FairInventories
namespace EffectiveBasis

open scoped Topology

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Dense cosets can realize compatible equality blocks while preserving every strict cross-block gap. -/
theorem dense_coset_difference_constraints (Γ : AddSubgroup ℝ) (hΓ : Dense (Γ : Set ℝ))
    (f : A → B) (hf : Function.Surjective f) (ξ p : A → ℝ) (c : A → A → ℝ)
    (hweak : ∀ a b, f a = f b → p b - p a ≤ c a b)
    (hstrict : ∀ a b, f a ≠ f b → p b - p a < c a b)
    (hcompatible : ∀ a b, f a = f b → (p a - ξ a) - (p b - ξ b) ∈ Γ) :
    ∃ y : A → ℝ, (∀ a, y a - ξ a ∈ Γ) ∧ (∀ a b, y b - y a ≤ c a b) ∧
      ∀ a b, f a = f b → y b - y a = p b - p a := by
  classical
  have hev : ∀ᶠ t : B → ℝ in 𝓝 0, ∀ a b, f a ≠ f b →
      (p b + t (f b)) - (p a + t (f a)) < c a b := by
    rw [Filter.eventually_all]
    intro a
    rw [Filter.eventually_all]
    intro b
    by_cases hab : f a = f b
    · exact Filter.Eventually.of_forall fun _ h => (h hab).elim
    · have hc : ContinuousAt (fun t : B → ℝ => (p b + t (f b)) - (p a + t (f a))) 0 := by fun_prop
      have hh := hc.eventually (isOpen_Iio.mem_nhds (by simpa using hstrict a b hab))
      exact hh.mono fun _ ht _ => ht
  obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff.mp hev
  choose rep hrep using hf
  have hchoose : ∀ b : B, ∃ g : ℝ, g ∈ Γ ∧
      p (rep b) - ξ (rep b) - ε / 2 < g ∧ g < p (rep b) - ξ (rep b) + ε / 2 := by
    intro b
    exact hΓ.exists_between (by linarith)
  choose g hg hgl hgu using hchoose
  let t : B → ℝ := fun b => g b - (p (rep b) - ξ (rep b))
  have ht : dist t 0 < ε := by
    rw [dist_zero_right]
    apply (pi_norm_lt_iff hε).mpr
    intro b
    change |t b| < ε
    rw [abs_lt]
    dsimp [t]
    constructor <;> linarith [hgl b, hgu b]
  let y : A → ℝ := fun a => p a + t (f a)
  refine ⟨y, ?_, ?_, ?_⟩
  · intro a
    have hcomp := hcompatible a (rep (f a)) (hrep (f a)).symm
    convert Γ.add_mem hcomp (hg (f a)) using 1
    dsimp [y, t]
    ring
  · intro a b
    by_cases hab : f a = f b
    · dsimp [y]
      rw [hab]
      simpa only [add_sub_add_right_eq_sub] using hweak a b hab
    · exact (hsmall ht a b hab).le
  · intro a b hab
    dsimp [y]
    rw [hab]
    ring

end EffectiveBasis
end FairInventories
