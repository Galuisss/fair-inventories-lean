import FairInventories.EffectiveRootField

namespace FairInventories
namespace EffectiveBasis
namespace AlgebraicInput

open scoped Polynomial

def decideRootPolynomialNonpositive (D : RootData) (q : ℚ[X]) : Decidable (evalReal q D.root ≤ 0) :=
  let result := computePolynomialNonpositive D.polynomial D.monic D.irreducible D.lower D.upper D.existsRoot q
  if hb : result.1 = true then isTrue ((result.2 D.root D.certificate).mp hb)
  else isFalse (fun h => hb ((result.2 D.root D.certificate).mpr h))

def decideRepNonpositive {D : RootData} (q : FieldRep D) : Decidable (repValue q ≤ 0) := by
  letI := decideRootPolynomialNonpositive D q.den
  by_cases hd : evalReal q.den D.root ≤ 0
  · have hd' : evalReal q.den D.root < 0 := lt_of_le_of_ne hd q.den_ne
    letI := decideRootPolynomialNonpositive D (polyNeg q.num)
    apply decidable_of_iff (evalReal (polyNeg q.num) D.root ≤ 0)
    simp only [eval_polyNeg, neg_nonpos]
    simpa only [repValue, zero_mul] using
      (div_le_iff_of_neg hd' : evalReal q.num D.root / evalReal q.den D.root ≤ 0 ↔
        0 * evalReal q.den D.root ≤ evalReal q.num D.root).symm
  · have hd' : 0 < evalReal q.den D.root := lt_of_not_ge hd
    letI := decideRootPolynomialNonpositive D q.num
    apply decidable_of_iff (evalReal q.num D.root ≤ 0)
    simpa only [repValue, zero_mul] using
      (div_le_iff₀ hd' : evalReal q.num D.root / evalReal q.den D.root ≤ 0 ↔
        evalReal q.num D.root ≤ 0 * evalReal q.den D.root).symm

def decideRepLe {D : RootData} (q r : FieldRep D) : Decidable (repValue q ≤ repValue r) := by
  letI := decideRepNonpositive (repAdd q (repNeg r))
  apply decidable_of_iff (repValue (repAdd q (repNeg r)) ≤ 0)
  simp only [repValue_add, repValue_neg]
  exact sub_nonpos

instance rootPartialOrder (D : RootData) : PartialOrder (RootField D) where
  le x y := embedFun D x ≤ embedFun D y
  lt x y := embedFun D x < embedFun D y
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h h' := embedFun_injective D (le_antisymm h h')
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge

instance rootDecidableLE (D : RootData) : DecidableLE (RootField D) :=
  fun x y => Quotient.recOnSubsingleton₂ x y (fun q r => decideRepLe q r)

instance rootLinearOrder (D : RootData) : LinearOrder (RootField D) where
  __ := rootPartialOrder D
  le_total a b := le_total (embedFun D a) (embedFun D b)
  toDecidableLE := rootDecidableLE D

/-- Prefer the computed comparison over the generic quotient equality instance. -/
instance (priority := 2000) rootDecidableEq (D : RootData) : DecidableEq (RootField D) :=
  (rootLinearOrder D).toDecidableEq

theorem root_le_iff (D : RootData) (x y : RootField D) : embed D x ≤ embed D y ↔ x ≤ y := Iff.rfl

theorem root_lt_iff (D : RootData) (x y : RootField D) : embed D x < embed D y ↔ x < y := Iff.rfl

instance rootStrictOrderedRing (D : RootData) : IsStrictOrderedRing (RootField D) :=
  Function.Injective.isStrictOrderedRing (embed D) (map_zero _) (map_one _) (map_add _) (map_mul _)
    (root_le_iff D _ _) (root_lt_iff D _ _)

theorem strictMono_embed (D : RootData) : StrictMono (embed D) := fun _ _ h => h

/-- A computable symmetric integer bound for an algebraic field element. -/
def integerBound (D : RootData) (x : RootField D) : ℕ :=
  Nat.find (show ∃ N : ℕ, -(N : RootField D) ≤ x ∧ x < N from by
    obtain ⟨N, hN⟩ := exists_nat_gt |embed D x|
    refine ⟨N, ?_, ?_⟩
    · apply (root_le_iff D _ _).mp
      simp only [map_neg, map_natCast]
      linarith [neg_abs_le (embed D x)]
    · apply (root_lt_iff D _ _).mp
      simpa only [map_natCast] using (le_abs_self (embed D x)).trans_lt hN)

theorem integerBound_spec (D : RootData) (x : RootField D) :
    -(integerBound D x : RootField D) ≤ x ∧ x < integerBound D x := by
  unfold integerBound
  exact Nat.find_spec (p := fun N : ℕ => -(N : RootField D) ≤ x ∧ x < N) _

def floorCandidates (D : RootData) (x : RootField D) : Finset ℤ :=
  (Finset.Icc (-(integerBound D x : ℤ)) (integerBound D x)).filter fun z => (z : RootField D) ≤ x

theorem floorCandidates_nonempty (D : RootData) (x : RootField D) : (floorCandidates D x).Nonempty := by
  refine ⟨-(integerBound D x : ℤ), ?_⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
  simpa only [Int.cast_neg, Int.cast_natCast] using (integerBound_spec D x).1

/-- Executable integer floor, obtained by bounded exact comparison. -/
def rootFloor (D : RootData) (x : RootField D) : ℤ :=
  (floorCandidates D x).max' (floorCandidates_nonempty D x)

theorem rootFloor_bounds (D : RootData) (x : RootField D) :
    (rootFloor D x : RootField D) ≤ x ∧ x < (rootFloor D x : RootField D) + 1 := by
  have hmem := (floorCandidates D x).max'_mem (floorCandidates_nonempty D x)
  obtain ⟨hinterval, hlo⟩ := Finset.mem_filter.mp hmem
  refine ⟨hlo, ?_⟩
  by_contra hn
  have hx : ((rootFloor D x + 1 : ℤ) : RootField D) ≤ x := by
    simpa only [Int.cast_add, Int.cast_one] using le_of_not_gt hn
  have htop : rootFloor D x + 1 ≤ (integerBound D x : ℤ) := by
    have hh := hx.trans_lt (integerBound_spec D x).2
    have hh' : ((rootFloor D x + 1 : ℤ) : RootField D) < ((integerBound D x : ℤ) : RootField D) := by
      simpa only [Int.cast_natCast] using hh
    exact (Int.cast_lt.mp hh').le
  have hbottom : -(integerBound D x : ℤ) ≤ rootFloor D x + 1 := by
    have hh := (Finset.mem_Icc.mp hinterval).1
    change -(integerBound D x : ℤ) ≤ rootFloor D x at hh
    omega
  have hnext : rootFloor D x + 1 ∈ floorCandidates D x :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hbottom, htop⟩, hx⟩
  have hh := Finset.le_max' (floorCandidates D x) _ hnext
  change rootFloor D x + 1 ≤ rootFloor D x at hh
  omega

instance rootFloorRing (D : RootData) : FloorRing (RootField D) :=
  FloorRing.ofFloor _ (rootFloor D) (by
    intro z x
    constructor
    · intro hz
      by_contra hn
      have hh : rootFloor D x + 1 ≤ z := by omega
      have hh' : (rootFloor D x : RootField D) + 1 ≤ (z : RootField D) := by
        simpa only [Int.cast_add, Int.cast_one] using (Int.cast_le.mpr hh :
          ((rootFloor D x + 1 : ℤ) : RootField D) ≤ z)
      exact (rootFloor_bounds D x).2.not_ge (hh'.trans hz)
    · intro hz
      exact (Int.cast_le.mpr hz).trans (rootFloor_bounds D x).1)


end AlgebraicInput
end EffectiveBasis
end FairInventories
