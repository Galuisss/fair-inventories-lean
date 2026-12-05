import FairInventories.EffectiveSliceDecision

namespace FairInventories
namespace EffectiveBasis
namespace AlgebraicInput

open scoped BigOperators

variable (D : RootData) {n t : ℕ}

/-- The effective minimal basis in one inventory residue. All slice decisions are implemented. -/
def computeResidueBasis (hn : 0 < n) (v : Fin n → Fin t → RootField D)
    (r : Fin t → Fin (Fintype.card (Fin n))) : Finset (Fin t → ℕ) :=
  letI : DecidablePred (fun u => FeasibleEF (fun a z => embed D (v a z)) (stockInResidue r u)) :=
    fun u => decideAlgebraicPoint D v (stockInResidue r u)
  minimalBasis _ (residue_feasible_mono _ r) (decideAlgebraicBasisSlice D hn v r)

theorem computeResidueBasis_spec (hn : 0 < n) (v : Fin n → Fin t → RootField D)
    (r : Fin t → Fin (Fintype.card (Fin n))) (u : Fin t → ℕ) :
    u ∈ computeResidueBasis D hn v r ↔ u ∈ residueMinima (fun a z => embed D (v a z)) r := by
  letI : DecidablePred (fun u => FeasibleEF (fun a z => embed D (v a z)) (stockInResidue r u)) :=
    fun u => decideAlgebraicPoint D v (stockInResidue r u)
  exact minimalBasis_spec _ (residue_feasible_mono (fun a z => embed D (v a z)) r)
    (decideAlgebraicBasisSlice D hn v r) u

/-- Theorem 4.1: compute the entire EF inventory basis from a common algebraic-field input. -/
def computeInventoryBasis (hn : 0 < n) (v : Fin n → Fin t → RootField D) : Finset (Fin t → ℕ) :=
  Finset.univ.biUnion fun r => (computeResidueBasis D hn v r).image (stockInResidue r)

theorem computeInventoryBasis_spec (hn : 0 < n) (v : Fin n → Fin t → RootField D) (k : Fin t → ℕ) :
    k ∈ computeInventoryBasis D hn v ↔ k ∈ basisEF (fun a z => embed D (v a z)) := by
  constructor
  · intro hk
    obtain ⟨r, _, hkr⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hkr
    exact Set.mem_iUnion.mpr ⟨r, u, (computeResidueBasis_spec D hn v r u).mp hu, rfl⟩
  · intro hk
    obtain ⟨r, u, hu, rfl⟩ := Set.mem_iUnion.mp hk
    apply Finset.mem_biUnion.mpr
    exact ⟨r, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨u, (computeResidueBasis_spec D hn v r u).mpr hu, rfl⟩⟩

theorem computeInventoryBasis_feasible (hn : 0 < n) (v : Fin n → Fin t → RootField D)
    {k : Fin t → ℕ} (hk : k ∈ computeInventoryBasis D hn v) :
    FeasibleEF (fun a z => embed D (v a z)) k :=
  feasibleEF_of_mem_basis ((computeInventoryBasis_spec D hn v k).mp hk)

/-- Recover an allocation by the verified finite search at any known feasible inventory. -/
def allocationAt (v : Fin n → Fin t → RootField D) (k : Fin t → ℕ)
    (hk : FeasibleEF (fun a z => embed D (v a z)) k) : Fin n → Fin t → ℕ :=
  (findAllocationField v k).get (findAllocationField_complete (embed D) (strictMono_embed D) v k hk)

theorem allocationAt_spec (v : Fin n → Fin t → RootField D) (k : Fin t → ℕ)
    (hk : FeasibleEF (fun a z => embed D (v a z)) k) :
    Complete (allocationAt D v k hk) k ∧ EF (fun a z => embed D (v a z)) (allocationAt D v k hk) := by
  exact findAllocationField_sound (embed D) (strictMono_embed D) v k
    (Option.some_get (findAllocationField_complete (embed D) (strictMono_embed D) v k hk)).symm

/-- Return the computed basis together with a complete EF allocation at each point. -/
def computeInventoryBasisWithWitnesses (hn : 0 < n) (v : Fin n → Fin t → RootField D) :
    Finset ((Fin t → ℕ) × (Fin n → Fin t → ℕ)) :=
  (computeInventoryBasis D hn v).attach.image fun k =>
    (k.1, allocationAt D v k.1 (computeInventoryBasis_feasible D hn v k.2))

theorem computeInventoryBasisWithWitnesses_sound (hn : 0 < n) (v : Fin n → Fin t → RootField D)
    {k : Fin t → ℕ} {x : Fin n → Fin t → ℕ}
    (h : (k, x) ∈ computeInventoryBasisWithWitnesses D hn v) :
    k ∈ basisEF (fun a z => embed D (v a z)) ∧ Complete x k ∧ EF (fun a z => embed D (v a z)) x := by
  obtain ⟨β, _, heq⟩ := Finset.mem_image.mp h
  have hfst : β.1 = k := congrArg Prod.fst heq
  have hsnd : allocationAt D v β.1 (computeInventoryBasis_feasible D hn v β.2) = x := congrArg Prod.snd heq
  subst k
  subst x
  exact ⟨(computeInventoryBasis_spec D hn v β.1).mp β.2,
    allocationAt_spec D v β.1 (computeInventoryBasis_feasible D hn v β.2)⟩

theorem computeInventoryBasisWithWitnesses_complete (hn : 0 < n) (v : Fin n → Fin t → RootField D)
    {k : Fin t → ℕ} (hk : k ∈ basisEF (fun a z => embed D (v a z))) :
    ∃ x, (k, x) ∈ computeInventoryBasisWithWitnesses D hn v := by
  have hkb := (computeInventoryBasis_spec D hn v k).mpr hk
  exact ⟨allocationAt D v k (computeInventoryBasis_feasible D hn v hkb), Finset.mem_image.mpr
    ⟨⟨k, hkb⟩, Finset.mem_attach _ _, rfl⟩⟩

/-- The executable basis describes every inventory, with the paper's complete-round periods. -/
theorem feasible_iff_computed_basis (hn : 0 < n) (v : Fin n → Fin t → RootField D) (k : Fin t → ℕ) :
    FeasibleEF (fun a z => embed D (v a z)) k ↔
      ∃ β ∈ computeInventoryBasis D hn v, ∃ w : Fin t → ℕ,
        k = fun z => β z + n * w z := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [feasibleEF_iff_basis]
  simp only [computeInventoryBasis_spec, Fintype.card_fin]

end AlgebraicInput
end EffectiveBasis
end FairInventories
