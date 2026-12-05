import FairInventories.EffectiveNormalization

namespace FairInventories
namespace EffectiveBasis

open scoped BigOperators
open StableEF AlgebraicInput

variable (D : RootData) {n t : ℕ}

def fieldIntUtil (w : Fin t → RootField D) (x : Fin t → ℤ) : RootField D := ∑ z, w z * x z

theorem embed_fieldIntUtil (w : Fin t → RootField D) (x : Fin t → ℤ) :
    embed D (fieldIntUtil D w x) = intUtil (fun z => embed D (w z)) x := by
  simp [fieldIntUtil, intUtil]

theorem fieldIntUtil_add (w : Fin t → RootField D) (x y : Fin t → ℤ) :
    fieldIntUtil D w (x + y) = fieldIntUtil D w x + fieldIntUtil D w y := by
  simp [fieldIntUtil, mul_add, Finset.sum_add_distrib]

theorem fieldIntUtil_sub (w : Fin t → RootField D) (x y : Fin t → ℤ) :
    fieldIntUtil D w (x - y) = fieldIntUtil D w x - fieldIntUtil D w y := by
  simp [fieldIntUtil, mul_sub, Finset.sum_sub_distrib]

def outsideUtil (v : Fin n → Fin t → RootField D) (H : Finset (Fin t))
    (f : Fin n → Fin t → ℕ) (a b : Fin n) : RootField D :=
  ∑ z, if z ∈ H then 0 else v a z * (f b z : RootField D)

abbrev ProjectionClass (v : Fin n → Fin t → RootField D) (H : Finset (Fin t)) (a : Fin n) :=
  {b : Fin n // projectedRow D v H b = projectedRow D v H a}

instance projectionClassFintype (v : Fin n → Fin t → RootField D) (H : Finset (Fin t)) (a : Fin n) :
    Fintype (ProjectionClass D v H a) := inferInstanceAs (Fintype (Subtype _))

instance projectionClassEncodable (v : Fin n → Fin t → RootField D) (H : Finset (Fin t)) (a : Fin n) :
    Encodable (ProjectionClass D v H a) := inferInstanceAs (Encodable (Subtype _))

def classEquiv (v : Fin n → Fin t → RootField D) (H : Finset (Fin t)) (a : Fin n) :
    ProjectionClass D v H a ≃ Fin (Fintype.card (ProjectionClass D v H a)) := Encodable.fintypeEquivFin

def classMember (v : Fin n → Fin t → RootField D) (H : Finset (Fin t)) (a : Fin n)
    (i : Fin (Fintype.card (ProjectionClass D v H a))) : Fin n := ((classEquiv D v H a).symm i).val

theorem classMember_projection (v : Fin n → Fin t → RootField D) (H : Finset (Fin t)) (a : Fin n)
    (i : Fin (Fintype.card (ProjectionClass D v H a))) :
    projectedRow D v H (classMember D v H a i) = projectedRow D v H a := ((classEquiv D v H a).symm i).property

def classAnchor (v : Fin n → Fin t → RootField D) (H : Finset (Fin t)) (a : Fin n) :
    Fin (Fintype.card (ProjectionClass D v H a)) := classEquiv D v H a ⟨a, rfl⟩

def classXi (v : Fin n → Fin t → RootField D) (H : Finset (Fin t))
    (ρ : Fin n → Fin t → Fin n) (a : Fin n) (i : Fin (Fintype.card (ProjectionClass D v H a))) : RootField D :=
  fieldIntUtil D (projectedRow D v H a) (fun z => (ρ (classMember D v H a i) z : ℕ))

def classOutsideDifference (v : Fin n → Fin t → RootField D) (H : Finset (Fin t))
    (f : Fin n → Fin t → ℕ) (a : Fin n)
    (i j : Fin (Fintype.card (ProjectionClass D v H a))) : RootField D :=
  outsideUtil D v H f (classMember D v H a i) (classMember D v H a i) -
    outsideUtil D v H f (classMember D v H a i) (classMember D v H a j)

/-- Independent integer trades within one projected class. -/
def ClassTest (v : Fin n → Fin t → RootField D) (H : Finset (Fin t))
    (f : Fin n → Fin t → ℕ) (ρ : Fin n → Fin t → Fin n) (a : Fin n) : Prop :=
  ∃ z : Fin (Fintype.card (ProjectionClass D v H a)) → Fin t → ℤ,
    ∀ i j, fieldIntUtil D (fun k => (n : RootField D) * projectedRow D v H a k) (z j - z i) ≤
      classOutsideDifference D v H f a i j - classXi D v H ρ a j + classXi D v H ρ a i

def decideClassTest (v : Fin n → Fin t → RootField D) (H : Finset (Fin t))
    (f : Fin n → Fin t → ℕ) (ρ : Fin n → Fin t → Fin n) (a : Fin n) : Decidable (ClassTest D v H f ρ a) := by
  let g := fun k => (n : RootField D) * projectedRow D v H a k
  let ξ := classXi D v H ρ a
  let c := classOutsideDifference D v H f a
  letI := decideCosetConstraints D g ξ c (classAnchor D v H a)
  apply decidable_of_iff (∃ y : Fin (Fintype.card (ProjectionClass D v H a)) → ℝ, (∀ i, y i - embed D (ξ i) ∈ generatedGroup D g) ∧
    ∀ i j, y j - y i ≤ embed D (c i j))
  exact coset_constraints_iff_integer_lifts D g ξ c

/-- The representative chosen for a projected row class. -/
def classRepresentative (v : Fin n → Fin t → RootField D) (H : Finset (Fin t)) (a : Fin n) : Fin n :=
  (Finset.univ.filter fun b => projectedRow D v H b = projectedRow D v H a).min'
    ⟨a, by simp⟩

theorem classRepresentative_projection (v : Fin n → Fin t → RootField D) (H : Finset (Fin t)) (a : Fin n) :
    projectedRow D v H (classRepresentative D v H a) = projectedRow D v H a := by
  exact (Finset.mem_filter.mp ((Finset.univ.filter fun b => projectedRow D v H b = projectedRow D v H a).min'_mem _)).2

theorem classRepresentative_eq (v : Fin n → Fin t → RootField D) (H : Finset (Fin t)) {a b : Fin n}
    (hab : projectedRow D v H a = projectedRow D v H b) :
    classRepresentative D v H a = classRepresentative D v H b := by
  simp only [classRepresentative, hab]


def classPoint (v : Fin n → Fin t → RootField D) (H : Finset (Fin t)) (a b : Fin n)
    (hb : projectedRow D v H b = projectedRow D v H a) :
    Fin (Fintype.card (ProjectionClass D v H a)) := classEquiv D v H a ⟨b, hb⟩

@[simp] theorem classMember_point (v : Fin n → Fin t → RootField D) (H : Finset (Fin t))
    (a b : Fin n) (hb : projectedRow D v H b = projectedRow D v H a) :
    classMember D v H a (classPoint D v H a b hb) = b := by
  change ((classEquiv D v H a).symm ((classEquiv D v H a) ⟨b, hb⟩)).val = b
  exact congrArg Subtype.val ((classEquiv D v H a).symm_apply_apply (⟨b, hb⟩ : ProjectionClass D v H a))

def GlobalTradeTest (v : Fin n → Fin t → RootField D) (H : Finset (Fin t))
    (f : Fin n → Fin t → ℕ) (ρ : Fin n → Fin t → Fin n) : Prop :=
  ∃ z : Fin n → Fin t → ℤ, ∀ a b, projectedRow D v H a = projectedRow D v H b →
    fieldIntUtil D (fun k => (n : RootField D) * projectedRow D v H a k) (z b - z a) ≤
      outsideUtil D v H f a a - outsideUtil D v H f a b -
        fieldIntUtil D (projectedRow D v H a) (fun k => (ρ b k : ℕ)) +
          fieldIntUtil D (projectedRow D v H a) (fun k => (ρ a k : ℕ))

theorem globalTradeTest_iff_classes (v : Fin n → Fin t → RootField D) (H : Finset (Fin t))
    (f : Fin n → Fin t → ℕ) (ρ : Fin n → Fin t → Fin n) :
    GlobalTradeTest D v H f ρ ↔ ∀ a, ClassTest D v H f ρ a := by
  classical
  constructor
  · rintro ⟨z, hz⟩ a
    refine ⟨fun i => z (classMember D v H a i), fun i j => ?_⟩
    have hi := classMember_projection D v H a i
    have hj := classMember_projection D v H a j
    have hh := hz (classMember D v H a i) (classMember D v H a j) (hi.trans hj.symm)
    simpa only [hi, classOutsideDifference, classXi] using hh
  · intro hall
    choose z hz using hall
    let rep := classRepresentative D v H
    let trades : Fin n → Fin t → ℤ := fun a => z (rep a)
      (classPoint D v H (rep a) a (classRepresentative_projection D v H a).symm)
    refine ⟨trades, fun a b hab => ?_⟩
    let r := rep a
    have hra : projectedRow D v H r = projectedRow D v H a := classRepresentative_projection D v H a
    have hrb : projectedRow D v H b = projectedRow D v H r := hab.symm.trans hra.symm
    have hrep : rep a = rep b := classRepresentative_eq D v H hab
    have hta : trades a = z r (classPoint D v H r a hra.symm) := rfl
    have htb : trades b = z r (classPoint D v H r b hrb) := by
      have transport : ∀ r s (he : r = s)
          (hr : projectedRow D v H b = projectedRow D v H r)
          (hs : projectedRow D v H b = projectedRow D v H s),
          z r (classPoint D v H r b hr) = z s (classPoint D v H s b hs) := by
        intro r s he hr hs
        subst s
        rfl
      exact transport (rep b) r hrep.symm (classRepresentative_projection D v H b).symm hrb
    rw [hta, htb]
    have hh := hz r (classPoint D v H r a hra.symm) (classPoint D v H r b hrb)
    simpa only [classOutsideDifference, classXi, classMember_point, hra] using hh

def decideGlobalTradeTest (v : Fin n → Fin t → RootField D) (H : Finset (Fin t))
    (f : Fin n → Fin t → ℕ) (ρ : Fin n → Fin t → Fin n) : Decidable (GlobalTradeTest D v H f ρ) := by
  letI (a : Fin n) := decideClassTest D v H f ρ a
  exact decidable_of_iff (∀ a, ClassTest D v H f ρ a) (globalTradeTest_iff_classes D v H f ρ).symm

end EffectiveBasis
end FairInventories
