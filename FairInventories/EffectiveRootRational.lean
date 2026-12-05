import FairInventories.EffectiveRootOrder

namespace FairInventories
namespace EffectiveBasis
namespace AlgebraicInput

open scoped Polynomial

def ofPolynomial (D : RootData) (p : ℚ[X]) : RootField D :=
  Quotient.mk _ ⟨p, polyMonomial 0 1, by simp⟩

@[simp] theorem embed_ofPolynomial (D : RootData) (p : ℚ[X]) :
    embed D (ofPolynomial D p) = evalReal p D.root := by
  change evalReal p D.root / evalReal (polyMonomial 0 1) D.root = _
  simp

def rootElement (D : RootData) : RootField D := ofPolynomial D (polyMonomial 1 1)

@[simp] theorem embed_rootElement (D : RootData) : embed D (rootElement D) = D.root := by
  simp [rootElement]

def repRationalCandidate {D : RootData} (q : FieldRep D) : ℚ :=
  let rd := rationalRemainder q.den D.polynomial D.monic
  let rn := rationalRemainder q.num D.polynomial D.monic
  rn.coeff rd.natDegree / rd.leadingCoeff

theorem remainder_den_ne_zero {D : RootData} (q : FieldRep D) :
    rationalRemainder q.den D.polynomial D.monic ≠ 0 := by
  intro hz
  apply q.den_ne
  apply (eval_zero_iff_remainder D.polynomial D.monic D.irreducible D.root D.certificate.root q.den).mpr
  simpa only [rationalRemainder_eq] using hz

theorem rationalCandidate_eq {D : RootData} (q : FieldRep D) (c : ℚ)
    (hc : repValue q = (c : ℝ)) : repRationalCandidate q = c := by
  have heval : evalReal (q.num - Polynomial.C c * q.den) D.root = 0 := by
    dsimp [repValue] at hc
    have hh := (div_eq_iff q.den_ne).mp hc
    simp only [evalReal, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    exact sub_eq_zero.mpr hh
  have hrem : q.num %ₘ D.polynomial = c • (q.den %ₘ D.polynomial) := by
    have hz := (eval_zero_iff_remainder D.polynomial D.monic D.irreducible D.root D.certificate.root _).mp heval
    rw [Polynomial.sub_modByMonic, Polynomial.C_mul', Polynomial.smul_modByMonic] at hz
    exact sub_eq_zero.mp hz
  have hcoef := congrArg (fun p : ℚ[X] => p.coeff (rationalRemainder q.den D.polynomial D.monic).natDegree) hrem
  have hn : (rationalRemainder q.den D.polynomial D.monic).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (remainder_den_ne_zero q)
  dsimp [repRationalCandidate]
  simp only [rationalRemainder_eq, Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_natDegree] at hcoef hn ⊢
  rw [hcoef]
  exact mul_div_cancel_right₀ _ hn

/-- Rationality test by coefficient proportionality in the common power basis. -/
def repRatValue? {D : RootData} (q : FieldRep D) : Option ℚ :=
  let c := repRationalCandidate q
  let difference := polySub q.num (polyMul (polyMonomial 0 c) q.den)
  if polyIsZero (rationalRemainder difference D.polynomial D.monic) then some c else none

theorem repRatValue_spec {D : RootData} (q : FieldRep D) (c : ℚ) :
    repRatValue? q = some c ↔ repValue q = (c : ℝ) := by
  unfold repRatValue?
  let r := repRationalCandidate q
  let difference := polySub q.num (polyMul (polyMonomial 0 r) q.den)
  have hcheck : polyIsZero (rationalRemainder difference D.polynomial D.monic) ↔ repValue q = (r : ℝ) := by
    rw [polyIsZero_iff, rationalRemainder_eq, ← eval_zero_iff_remainder D.polynomial D.monic D.irreducible D.root D.certificate.root]
    dsimp [difference]
    simp only [eval_polySub, eval_polyMul, eval_polyMonomial, pow_zero, mul_one, sub_eq_zero]
    exact (div_eq_iff q.den_ne).symm
  by_cases hz : polyIsZero (rationalRemainder difference D.polynomial D.monic)
  · rw [if_pos hz]
    constructor
    · intro he
      exact Option.some.inj he ▸ hcheck.mp hz
    · intro hc
      have hr : r = c := rationalCandidate_eq q c hc
      exact congrArg some hr
  · rw [if_neg hz]
    constructor
    · intro h
      cases h
    · intro hc
      have hr : r = c := rationalCandidate_eq q c hc
      exact (hz (hcheck.mpr (hr.symm ▸ hc))).elim

/-- Return a rational value precisely when the algebraic element is rational. -/
def ratValue? (D : RootData) : RootField D → Option ℚ :=
  Quotient.lift repRatValue? (by
    intro q r h
    apply Option.ext
    intro c
    rw [repRatValue_spec, repRatValue_spec]
    exact Iff.of_eq (congrArg (fun x : ℝ => x = (c : ℝ)) h))

theorem ratValue_spec (D : RootData) (x : RootField D) (c : ℚ) :
    ratValue? D x = some c ↔ embed D x = (c : ℝ) := by
  induction x using Quotient.inductionOn with
  | h q => exact repRatValue_spec q c

theorem ratValue_eq_some_iff (D : RootData) (x : RootField D) (c : ℚ) :
    ratValue? D x = some c ↔ x = (c : RootField D) := by
  rw [ratValue_spec]
  constructor
  · intro h
    apply embedFun_injective D
    change embed D x = embed D (c : RootField D)
    simpa only [map_ratCast] using h
  · intro h
    simp only [h, map_ratCast]

end AlgebraicInput
end EffectiveBasis
end FairInventories
