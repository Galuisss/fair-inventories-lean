import FairInventories.EffectiveRootRational
import FairInventories.EffectiveLinearEquations

namespace FairInventories
namespace EffectiveBasis
namespace AlgebraicInput

open scoped BigOperators Polynomial

def polyProduct : List ℚ[X] → ℚ[X]
  | [] => polyMonomial 0 1
  | p :: ps => polyMul p (polyProduct ps)

@[simp] theorem eval_polyProduct (ps : List ℚ[X]) (θ : ℝ) :
    evalReal (polyProduct ps) θ = (ps.map fun p => evalReal p θ).prod := by
  induction ps with
  | nil => simp [polyProduct]
  | cons p ps ih => simp [polyProduct, ih]

def scaledPolynomial {D : RootData} {n : ℕ} (q : Fin n → FieldRep D) (i : Fin n) : ℚ[X] :=
  polyMul (q i).num (polyProduct (List.ofFn fun j => if j = i then polyMonomial 0 1 else (q j).den))

theorem eval_scaledPolynomial {D : RootData} {n : ℕ} (q : Fin n → FieldRep D) (i : Fin n) :
    evalReal (scaledPolynomial q i) D.root = repValue (q i) * ∏ j, evalReal (q j).den D.root := by
  let d : Fin n → ℝ := fun j => evalReal (q j).den D.root
  have hprod : d i * (∏ j, if j = i then 1 else d j) = ∏ j, d j := by
    have h : (∏ j, (if j = i then d i else 1) * (if j = i then 1 else d j)) = ∏ j, d j := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = i <;> simp [hj]
    rw [Finset.prod_mul_distrib] at h
    simpa using h
  simp only [scaledPolynomial, eval_polyMul, eval_polyProduct, List.map_ofFn, List.prod_ofFn, Function.comp_apply]
  have hmap : (∏ j, evalReal (if j = i then polyMonomial 0 1 else (q j).den) D.root) =
      ∏ j, if j = i then 1 else d j := by
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j = i <;> simp [hj, d]
  rw [hmap]
  change evalReal (q i).num D.root * _ = (evalReal (q i).num D.root / d i) * _
  rw [← hprod]
  have hdi : d i ≠ 0 := (q i).den_ne
  field_simp [hdi]

def remainderCoordinates {D : RootData} {n : ℕ} (q : Fin n → FieldRep D) (i : Fin n) : ℚ[X] :=
  rationalRemainder (scaledPolynomial q i) D.polynomial D.monic

theorem remainderCoordinates_bound {D : RootData} {n : ℕ} (q : Fin n → FieldRep D) (i : Fin n) :
    (remainderCoordinates q i).natDegree < D.polynomial.natDegree := by
  rw [remainderCoordinates, rationalRemainder_eq]
  exact Polynomial.natDegree_modByMonic_lt _ D.monic D.irreducible.ne_one

@[simp] theorem evalReal_sum {n : ℕ} (p : Fin n → ℚ[X]) (θ : ℝ) :
    evalReal (∑ i, p i) θ = ∑ i, evalReal (p i) θ := by simp [evalReal, Polynomial.eval₂_finset_sum]

@[simp] theorem evalReal_smul (c : ℚ) (p : ℚ[X]) (θ : ℝ) :
    evalReal (c • p) θ = (c : ℝ) * evalReal p θ := by
  rw [Polynomial.smul_eq_C_mul]
  simp [evalReal]

/-- Coefficient equations for membership in the integer span of algebraic generators. -/
theorem rep_span_iff_coordinates {D : RootData} {t : ℕ} (g : Fin t → FieldRep D) (x : FieldRep D)
    (m : Fin t → ℤ) :
    (∑ j, repValue (g j) * (m j : ℝ)) = repValue x ↔
      ∀ i : Fin D.polynomial.natDegree,
        (∑ j, (remainderCoordinates (Fin.cons x g) j.succ).coeff i * (m j : ℚ)) =
          (remainderCoordinates (Fin.cons x g) 0).coeff i := by
  let q : Fin (t + 1) → FieldRep D := Fin.cons x g
  let S : ℚ[X] := (∑ j, (m j : ℚ) • scaledPolynomial q j.succ) - scaledPolynomial q 0
  let E : ℝ := ∏ i, evalReal (q i).den D.root
  have hE : E ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (q i).den_ne
  have hval : evalReal S D.root = E * ((∑ j, repValue (g j) * (m j : ℝ)) - repValue x) := by
    simp only [S, evalReal, Polynomial.eval₂_sub]
    change evalReal (∑ j, (m j : ℚ) • scaledPolynomial q j.succ) D.root - evalReal (scaledPolynomial q 0) D.root = _
    rw [evalReal_sum]
    simp only [evalReal_smul, eval_scaledPolynomial, q, Fin.cons_succ, Fin.cons_zero, Rat.cast_intCast]
    dsimp [E, q]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      ring
    · ring
  have hrem : S %ₘ D.polynomial = (∑ j, (m j : ℚ) • remainderCoordinates q j.succ) - remainderCoordinates q 0 := by
    simp only [S, Polynomial.sub_modByMonic, remainderCoordinates, rationalRemainder_eq]
    change (D.polynomial.modByMonicHom (∑ j, (m j : ℚ) • scaledPolynomial q j.succ)) - _ = _
    rw [map_sum]
    simp only [Polynomial.modByMonicHom_apply, Polynomial.smul_modByMonic]
  have hzero : evalReal S D.root = 0 ↔
      (∑ j, (m j : ℚ) • remainderCoordinates q j.succ) = remainderCoordinates q 0 := by
    rw [eval_zero_iff_remainder D.polynomial D.monic D.irreducible D.root D.certificate.root, hrem, sub_eq_zero]
  have hcoords : (∑ j, (m j : ℚ) • remainderCoordinates q j.succ) = remainderCoordinates q 0 ↔
      ∀ i : Fin D.polynomial.natDegree,
        (∑ j, (remainderCoordinates q j.succ).coeff i * (m j : ℚ)) = (remainderCoordinates q 0).coeff i := by
    constructor
    · intro hp i
      have hh := congrArg (fun p : ℚ[X] => p.coeff i) hp
      simpa [Polynomial.finset_sum_coeff, Polynomial.coeff_smul, mul_comm] using hh
    · intro hc
      ext k
      by_cases hk : k < D.polynomial.natDegree
      · simpa [Polynomial.finset_sum_coeff, Polynomial.coeff_smul, mul_comm] using hc ⟨k, hk⟩
      · have hcoeff : ∀ i, (remainderCoordinates q i).coeff k = 0 := fun i =>
          Polynomial.coeff_eq_zero_of_natDegree_lt ((remainderCoordinates_bound q i).trans_le (Nat.le_of_not_gt hk))
        simp [Polynomial.finset_sum_coeff, Polynomial.coeff_smul, hcoeff]
  rw [← hcoords, ← hzero, hval, mul_eq_zero, sub_eq_zero]
  simp only [hE, false_or]

/-- Exact integer-span membership for a finite family of concrete algebraic fractions. -/
def decideRepIntegerSpan {D : RootData} {t : ℕ} (g : Fin t → FieldRep D) (x : FieldRep D) :
    Decidable (∃ m : Fin t → ℤ, (∑ j, repValue (g j) * (m j : ℝ)) = repValue x) := by
  let q : Fin (t + 1) → FieldRep D := Fin.cons x g
  let M : Fin D.polynomial.natDegree → Fin t → ℚ := fun i j => (remainderCoordinates q j.succ).coeff i
  let b : Fin D.polynomial.natDegree → ℚ := fun i => (remainderCoordinates q 0).coeff i
  letI := decideRationalEquations M b
  apply decidable_of_iff (∃ m : Fin t → ℤ, ∀ i, (∑ j, M i j * (m j : ℚ)) = b i)
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, (rep_span_iff_coordinates g x m).mpr hm⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, (rep_span_iff_coordinates g x m).mp hm⟩

/-- Integer-span membership in the public common-number-field representation. -/
def decideIntegerSpan (D : RootData) {t : ℕ} (g : Fin t → RootField D) (x : RootField D) :
    Decidable (∃ m : Fin t → ℤ, (∑ j, embed D (g j) * (m j : ℝ)) = embed D x) :=
  Quotient.finRecOn g (fun reps => Quotient.recOnSubsingleton x (fun rep => decideRepIntegerSpan reps rep))
    (fun _ _ _ => Subsingleton.elim _ _)

end AlgebraicInput
end EffectiveBasis
end FairInventories
