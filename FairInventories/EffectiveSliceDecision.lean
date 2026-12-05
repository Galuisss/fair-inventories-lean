import FairInventories.EffectiveLocalDecision
import FairInventories.EffectiveInventoryBasis

namespace FairInventories
namespace EffectiveBasis

open scoped BigOperators
open AlgebraicInput

variable (D : RootData) {n t : ℕ}

/-- Least free stock in a residue, with the other coordinates prescribed. -/
def sliceBase (r : Fin t → Fin n) (H : Finset (Fin t)) (fixed : Fin t → ℕ) : Fin t → ℕ :=
  fun z => if z ∈ H then (r z : ℕ) else (r z : ℕ) + n * fixed z

/-- Slice nonemptiness is feasibility somewhere at its prescribed stocks and residue. -/
theorem slice_iff_somewhere (hn : 0 < n) (v : Fin n → Fin t → ℝ)
    (r : Fin t → Fin n) (H : Finset (Fin t)) (fixed : Fin t → ℕ) :
    SliceNonempty (fun u => FeasibleEF v (stockInResidue r u)) H fixed ↔
      SomewhereFeasible v H (sliceBase r H fixed) := by
  constructor
  · rintro ⟨u, hu, hs⟩
    refine ⟨stockInResidue r u, hu, ?_, ?_⟩
    · intro z hz
      simp only [stockInResidue, sliceBase, if_neg hz, hs z hz]
    · intro z
      change ((Fintype.card (Fin n) : ℕ) : ℤ) ∣ _
      rw [Fintype.card_fin]
      by_cases hz : z ∈ H
      · refine ⟨(u z : ℤ), ?_⟩
        simp only [stockInResidue, sliceBase, if_pos hz, Nat.cast_add, Nat.cast_mul]
        ring
      · simp only [stockInResidue, sliceBase, if_neg hz, hs z hz, sub_self]
        exact dvd_zero _
  · rintro ⟨k', hk', hout, hres⟩
    let u : Fin t → ℕ := fun z => if z ∈ H then k' z / n else fixed z
    have hstock : stockInResidue r u = k' := by
      ext z
      by_cases hz : z ∈ H
      · have hd : (n : ℤ) ∣ (k' z : ℤ) - (r z : ℕ) := by
          simpa only [Fintype.card_fin, sliceBase, if_pos hz] using hres z
        have hmod : (r z : ℕ) ≡ k' z [MOD n] :=
          Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hd)
        change (r z : ℕ) % n = k' z % n at hmod
        rw [Nat.mod_eq_of_lt (r z).isLt] at hmod
        simp only [stockInResidue, u, if_pos hz]
        rw [hmod]
        exact Nat.mod_add_div (k' z) n
      · simpa only [stockInResidue, u, if_neg hz, sliceBase] using (hout z hz).symm
    refine ⟨u, by simpa only [hstock] using hk', ?_⟩
    intro z hz
    simp [u, hz]

/-- A point decision using exact finite allocation enumeration, with no real arithmetic oracle. -/
def decideAlgebraicPoint (v : Fin n → Fin t → RootField D) (k : Fin t → ℕ) :
    Decidable (FeasibleEF (fun a z => embed D (v a z)) k) :=
  decidable_of_iff (∃ y : BoundedAllocation (A := Fin n) k, allocationTest v k y)
    (feasible_iff_bounded (embed D) (strictMono_embed D) v k).symm

/-- Effective empty-slice test at every residue of the inventory space. -/
def decideAlgebraicSlice (hn : 0 < n) (v : Fin n → Fin t → RootField D)
    (r : Fin t → Fin n) (H : Finset (Fin t)) (fixed : Fin t → ℕ) :
    Decidable (SliceNonempty (fun u => FeasibleEF (fun a z => embed D (v a z)) (stockInResidue r u)) H fixed) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let k := sliceBase r H fixed
  letI := decideLocalSigned D hn v H k
  apply decidable_of_iff (LocalSignedFeasible (fun a z => embed D (v a z)) H k)
  exact (local_signed_test_iff_somewhere _ H k).trans (slice_iff_somewhere hn _ r H fixed).symm

/-- Reindex the residue type used by the structural finite-basis theorem. -/
def agentResidue (r : Fin t → Fin (Fintype.card (Fin n))) : Fin t → Fin n :=
  fun z => Fin.cast (Fintype.card_fin n) (r z)

theorem agentResidue_stock (r : Fin t → Fin (Fintype.card (Fin n))) (u : Fin t → ℕ) :
    stockInResidue r u = stockInResidue (agentResidue r) u := by
  ext z
  simp [stockInResidue, agentResidue, Fintype.card_fin]

def decideAlgebraicBasisSlice (hn : 0 < n) (v : Fin n → Fin t → RootField D)
    (r : Fin t → Fin (Fintype.card (Fin n))) (H : Finset (Fin t)) (fixed : Fin t → ℕ) :
    Decidable (SliceNonempty (fun u => FeasibleEF (fun a z => embed D (v a z)) (stockInResidue r u)) H fixed) := by
  letI := decideAlgebraicSlice D hn v (agentResidue r) H fixed
  apply decidable_of_iff (SliceNonempty
    (fun u => FeasibleEF (fun a z => embed D (v a z)) (stockInResidue (agentResidue r) u)) H fixed)
  simp only [SliceNonempty, agentResidue_stock]

end EffectiveBasis
end FairInventories
