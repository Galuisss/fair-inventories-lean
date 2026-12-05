import FairInventories.EffectiveBasis
import FairInventories.EffectiveAllocation
import FairInventories.EffectiveLocalSlice

namespace FairInventories
namespace EffectiveBasis

open scoped BigOperators

variable {A G K : Type*} [Fintype A] [Fintype G] [DecidableEq A] [DecidableEq G]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem residue_feasible_mono (v : A → G → ℝ) (r : G → Fin (Fintype.card A)) :
    ∀ {u w}, u ≤ w → FeasibleEF v (stockInResidue r u) → FeasibleEF v (stockInResidue r w) := by
  intro u w huw hu
  convert feasibleEF_rounds v hu (fun z => w z - u z) using 1
  ext z
  simp only [stockInResidue, Nat.mul_sub]
  have hz := Nat.mul_le_mul_left (Fintype.card A) (huw z)
  omega

/-- Compute a residue basis once coordinate-slice emptiness is decidable. -/
def computeResidueBasis (e : K →+* ℝ) (he : StrictMono e) (w : A → G → K)
    (r : G → Fin (Fintype.card A))
    (decSlice : ∀ H fixed, Decidable
      (SliceNonempty (fun u => FeasibleEF (fun a z => e (w a z)) (stockInResidue r u)) H fixed)) :
    Finset (G → ℕ) :=
  letI : DecidablePred (fun u => FeasibleEF (fun a z => e (w a z)) (stockInResidue r u)) :=
    fun u => decideFeasibleField e he w (stockInResidue r u)
  minimalBasis _ (residue_feasible_mono _ r) decSlice

theorem computeResidueBasis_spec (e : K →+* ℝ) (he : StrictMono e) (w : A → G → K)
    (r : G → Fin (Fintype.card A))
    (decSlice : ∀ H fixed, Decidable
      (SliceNonempty (fun u => FeasibleEF (fun a z => e (w a z)) (stockInResidue r u)) H fixed))
    (u : G → ℕ) :
    u ∈ computeResidueBasis e he w r decSlice ↔ u ∈ residueMinima (fun a z => e (w a z)) r := by
  letI : DecidablePred (fun u => FeasibleEF (fun a z => e (w a z)) (stockInResidue r u)) :=
    fun u => decideFeasibleField e he w (stockInResidue r u)
  exact minimalBasis_spec _ (residue_feasible_mono (fun a z => e (w a z)) r) decSlice u

/-- Combine the finitely many computed residue bases. -/
def computeInventoryBasis (e : K →+* ℝ) (he : StrictMono e) (w : A → G → K)
    (decSlice : ∀ (r : G → Fin (Fintype.card A)) H fixed, Decidable
      (SliceNonempty (fun u => FeasibleEF (fun a z => e (w a z)) (stockInResidue r u)) H fixed)) :
    Finset (G → ℕ) :=
  Finset.univ.biUnion fun r => (computeResidueBasis e he w r (decSlice r)).image (stockInResidue r)

theorem computeInventoryBasis_spec (e : K →+* ℝ) (he : StrictMono e) (w : A → G → K)
    (decSlice : ∀ (r : G → Fin (Fintype.card A)) H fixed, Decidable
      (SliceNonempty (fun u => FeasibleEF (fun a z => e (w a z)) (stockInResidue r u)) H fixed))
    (k : G → ℕ) :
    k ∈ computeInventoryBasis e he w decSlice ↔ k ∈ basisEF (fun a z => e (w a z)) := by
  constructor
  · intro hk
    obtain ⟨r, _, hkr⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hkr
    exact Set.mem_iUnion.mpr ⟨r, u, (computeResidueBasis_spec e he w r (decSlice r) u).mp hu, rfl⟩
  · intro hk
    obtain ⟨r, u, hu, rfl⟩ := Set.mem_iUnion.mp hk
    apply Finset.mem_biUnion.mpr
    refine ⟨r, Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
    exact ⟨u, (computeResidueBasis_spec e he w r (decSlice r) u).mpr hu, rfl⟩

end EffectiveBasis
end FairInventories
