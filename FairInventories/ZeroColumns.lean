import FairInventories.Unenvied
import FairInventories.Projection

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G]

theorem util_restrict_of_zero_outside (H : Finset G) (v : G → ℝ) (x : G → ℕ)
    (hv : ∀ z ∉ H, v z = 0) : util v x = util (restrictRow H v) (fun z : H => x z) := by
  classical
  unfold util
  rw [← Finset.sum_subset (Finset.subset_univ H) (fun z _ hz => by simp [hv _ hz])]
  exact Finset.sum_subtype H (fun _ => Iff.rfl) _

theorem feasibleEFX_restrict_zero [Nonempty A] (H : Finset G) (v : A → G → ℝ) (k : G → ℕ)
    (hv : ∀ i z, z ∉ H → v i z = 0) :
    FeasibleEFX v k ↔ FeasibleEFX (fun a => restrictRow H (v a)) (fun z : H => k z) := by
  classical
  constructor
  · rintro ⟨x,hc,he⟩
    refine ⟨fun i (z : H) => x i z,fun z => hc z,?_⟩
    intro i j z hz
    simpa only [util_restrict_of_zero_outside H _ _ (hv i),restrictRow] using he i j z hz
  · intro h
    obtain ⟨x,hc,he,w,hw⟩ := exists_unenvied_efx h
    let y (a : A) (z : G) := if hz : z ∈ H then x a ⟨z,hz⟩ else if a = w then k z else 0
    have hy (a i : A) : util (v i) (y a) = util (restrictRow H (v i)) (x a) := by
      rw [util_restrict_of_zero_outside H _ _ (hv i)]
      congr 1; funext z; simp [y,z.property]
    refine ⟨y,?_,?_⟩
    · intro z
      by_cases hz : z ∈ H
      · simpa [y,hz] using hc ⟨z,hz⟩
      · simp [y,hz]
    · intro i j z hz
      rw [hy,hy]
      by_cases h' : z ∈ H
      · exact he i j ⟨z,h'⟩ (by simpa [y,h'] using hz)
      · have hj : j = w := by by_contra h''; simp [y,h',h''] at hz
        rw [hv i z h',sub_zero,hj]; exact hw i

def restrictStockHom (H : Finset G) : (G → ℕ) →+ (H → ℕ) where
  toFun k z := k z
  map_add' _ _ := rfl
  map_zero' := rfl

theorem semilinear_of_restrict_zero [Nonempty A] (H : Finset G) (v : A → G → ℝ)
    (hv : ∀ i z, z ∉ H → v i z = 0)
    (hs : IsSemilinearSet {k | FeasibleEFX (fun i => restrictRow H (v i)) k}) :
    IsSemilinearSet {k | FeasibleEFX v k} := by
  convert hs.preimage (restrictStockHom H) using 1
  ext k; exact feasibleEFX_restrict_zero H v k hv

end FairInventories
