import FairInventories.Basic

namespace FairInventories
namespace EffectiveBasis

open scoped BigOperators

variable {A G K : Type*} [Fintype A] [Fintype G] [DecidableEq A] [DecidableEq G] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def fieldUtil (w : G → K) (x : G → ℕ) : K := ∑ z, w z * x z

@[simp] theorem map_fieldUtil (e : K →+* ℝ) (w : G → K) (x : G → ℕ) :
    e (fieldUtil w x) = util (fun z => e (w z)) x := by
  simp [fieldUtil, util]

abbrev BoundedAllocation (k : G → ℕ) := A → (z : G) → Fin (k z + 1)

def boundedAllocation {k : G → ℕ} (y : BoundedAllocation (A := A) k) : A → G → ℕ :=
  fun a z => (y a z).val

def allocationTest (w : A → G → K) (k : G → ℕ) (y : BoundedAllocation (A := A) k) : Prop :=
  Complete (boundedAllocation y) k ∧
    ∀ a b, fieldUtil (w a) (boundedAllocation y b) ≤ fieldUtil (w a) (boundedAllocation y a)

instance allocationTestDecidable (w : A → G → K) (k : G → ℕ)
    (y : BoundedAllocation (A := A) k) : Decidable (allocationTest w k y) := by
  unfold allocationTest Complete
  infer_instance

theorem feasible_iff_bounded (e : K →+* ℝ) (he : StrictMono e) (w : A → G → K) (k : G → ℕ) :
    FeasibleEF (fun a z => e (w a z)) k ↔ ∃ y : BoundedAllocation (A := A) k, allocationTest w k y := by
  constructor
  · rintro ⟨x, hx, hef⟩
    have hbound : ∀ a z, x a z ≤ k z := by
      intro a z
      rw [← hx z]
      exact Finset.single_le_sum (f := fun a => x a z) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    let y : BoundedAllocation (A := A) k := fun a z => ⟨x a z, Nat.lt_succ_of_le (hbound a z)⟩
    refine ⟨y, hx, fun a b => ?_⟩
    change fieldUtil (w a) (x b) ≤ fieldUtil (w a) (x a)
    apply he.le_iff_le.mp
    simpa only [map_fieldUtil] using hef a b
  · rintro ⟨y, hyc, hye⟩
    refine ⟨boundedAllocation y, hyc, fun a b => ?_⟩
    have hh := he.monotone (hye a b)
    simpa only [map_fieldUtil] using hh

/-- Exhaustive point decision, using exact arithmetic in the supplied ordered field. -/
def decideFeasibleField (e : K →+* ℝ) (he : StrictMono e) (w : A → G → K) (k : G → ℕ) :
    Decidable (FeasibleEF (fun a z => e (w a z)) k) :=
  decidable_of_iff (∃ y : BoundedAllocation (A := A) k, allocationTest w k y)
    (feasible_iff_bounded e he w k).symm

/-- Exhaustive witness search at a prescribed inventory. -/
def findAllocationField (w : A → G → K) (k : G → ℕ)
    [Encodable (BoundedAllocation (A := A) k)] : Option (A → G → ℕ) :=
  let r : BoundedAllocation (A := A) k → BoundedAllocation (A := A) k → Prop :=
    fun x y => Encodable.encode x ≤ Encodable.encode y
  letI : DecidableRel r := fun _ _ => inferInstance
  letI : IsTrans (BoundedAllocation (A := A) k) r := ⟨fun _ _ _ => le_trans⟩
  letI : Std.Antisymm r := ⟨fun _ _ h h' => Encodable.encode_injective (le_antisymm h h')⟩
  letI : Std.Total r := ⟨fun _ _ => le_total _ _⟩
  (((Finset.univ : Finset (BoundedAllocation (A := A) k)).sort r).find?
    (fun y => decide (allocationTest w k y))).map boundedAllocation

theorem findAllocationField_sound (e : K →+* ℝ) (he : StrictMono e) (w : A → G → K) (k : G → ℕ)
    [Encodable (BoundedAllocation (A := A) k)] {x : A → G → ℕ} (hx : findAllocationField w k = some x) :
    Complete x k ∧ EF (fun a z => e (w a z)) x := by
  unfold findAllocationField at hx
  obtain ⟨y, hy, hxy⟩ := Option.map_eq_some_iff.mp hx
  subst x
  have hyb : decide (allocationTest w k y) = true := List.find?_some (p := fun y => decide (allocationTest w k y)) hy
  have htest : allocationTest w k y := of_decide_eq_true hyb
  refine ⟨htest.1, fun a b => ?_⟩
  have hh := (he.monotone (htest.2 a b))
  simpa only [map_fieldUtil] using hh

theorem findAllocationField_complete (e : K →+* ℝ) (he : StrictMono e) (w : A → G → K)
    (k : G → ℕ) [Encodable (BoundedAllocation (A := A) k)] (hk : FeasibleEF (fun a z => e (w a z)) k) :
    (findAllocationField w k).isSome := by
  obtain ⟨y, hy⟩ := (feasible_iff_bounded e he w k).mp hk
  simp only [findAllocationField, Option.isSome_map]
  apply List.find?_isSome.mpr
  exact ⟨y, by simp, decide_eq_true hy⟩

end EffectiveBasis
end FairInventories
