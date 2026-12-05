import FairInventories.EffectiveAlgebraicBall

namespace FairInventories
namespace EffectiveBasis
namespace AlgebraicInput

open scoped BigOperators Polynomial

def polynomialFromCoeffs (d : ℕ) (c : ℕ → ℚ) : ℚ[X] :=
  Polynomial.ofFinsupp { coeff := {
    support := (Finset.range d).filter fun n => c n ≠ 0
    toFun := fun n => if n < d then c n else 0
    mem_support_toFun := by intro n; by_cases hn : n < d <;> simp [hn]
  } }

@[simp] theorem coeff_polynomialFromCoeffs (d : ℕ) (c : ℕ → ℚ) (n : ℕ) :
    (polynomialFromCoeffs d c).coeff n = if n < d then c n else 0 := rfl

def polyZero : ℚ[X] := polynomialFromCoeffs 0 (fun _ => 0)

theorem polyZero_eq : polyZero = 0 := by ext n; simp [polyZero]

def polyAdd (p q : ℚ[X]) : ℚ[X] :=
  polynomialFromCoeffs (max p.natDegree q.natDegree + 1) (fun n => p.coeff n + q.coeff n)

def polyNeg (p : ℚ[X]) : ℚ[X] :=
  polynomialFromCoeffs (p.natDegree + 1) (fun n => -p.coeff n)

def polySub (p q : ℚ[X]) : ℚ[X] := polyAdd p (polyNeg q)

def polyMul (p q : ℚ[X]) : ℚ[X] :=
  polynomialFromCoeffs (p.natDegree + q.natDegree + 1)
    (fun n => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, p.coeff ij.1 * q.coeff ij.2)

def polyMonomial (n : ℕ) (c : ℚ) : ℚ[X] :=
  polynomialFromCoeffs (n + 1) (fun i => if i = n then c else 0)

theorem polyAdd_eq (p q : ℚ[X]) : polyAdd p q = p + q := by
  ext n
  simp only [polyAdd, coeff_polynomialFromCoeffs, Polynomial.coeff_add]
  split_ifs with h
  · rfl
  · have hp : p.natDegree < n := by omega
    have hq : q.natDegree < n := by omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hp, Polynomial.coeff_eq_zero_of_natDegree_lt hq]

theorem polyNeg_eq (p : ℚ[X]) : polyNeg p = -p := by
  ext n
  simp only [polyNeg, coeff_polynomialFromCoeffs, Polynomial.coeff_neg]
  split_ifs with h
  · rfl
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n)]

theorem polySub_eq (p q : ℚ[X]) : polySub p q = p - q := by
  simp [polySub, polyAdd_eq, polyNeg_eq, sub_eq_add_neg]

theorem polyMul_eq (p q : ℚ[X]) : polyMul p q = p * q := by
  ext n
  simp only [polyMul, coeff_polynomialFromCoeffs]
  split_ifs with h
  · exact (Polynomial.coeff_mul p q n).symm
  · have hh : (p * q).natDegree < n := lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt hh).symm

theorem polyMonomial_eq (n : ℕ) (c : ℚ) : polyMonomial n c = Polynomial.monomial n c := by
  ext i
  simp only [polyMonomial, coeff_polynomialFromCoeffs, Polynomial.coeff_monomial]
  by_cases h : i = n
  · subst i; simp
  · simp [h, Ne.symm h]

def polyIsZero (p : ℚ[X]) : Prop := ∀ n : Fin (p.natDegree + 1), p.coeff n = 0

instance polyIsZeroDecidable (p : ℚ[X]) : Decidable (polyIsZero p) :=
  inferInstanceAs (Decidable (∀ n : Fin (p.natDegree + 1), p.coeff n = 0))

theorem polyIsZero_iff (p : ℚ[X]) : polyIsZero p ↔ p = 0 := by
  constructor
  · intro h
    ext n
    by_cases hn : n < p.natDegree + 1
    · exact h ⟨n, hn⟩
    · simpa only [Polynomial.coeff_zero] using Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n)
  · intro h n
    simp [h]

/-- Executable monic remainder, using explicit rational coefficient operations. -/
def rationalRemainder (p q : ℚ[X]) (hq : q.Monic) : ℚ[X] :=
  if h : q.degree ≤ p.degree ∧ ¬ polyIsZero p then
    let z := polyMonomial (p.natDegree - q.natDegree) p.leadingCoeff
    rationalRemainder (polySub p (polyMul q z)) q hq
  else p
termination_by p
decreasing_by
  rw [polySub_eq, polyMul_eq, polyMonomial_eq, ← Polynomial.C_mul_X_pow_eq_monomial]
  exact Polynomial.div_wf_lemma ⟨h.1, fun hp => h.2 ((polyIsZero_iff p).mpr hp)⟩ hq

theorem rationalRemainder_eq (p q : ℚ[X]) (hq : q.Monic) : rationalRemainder p q hq = p %ₘ q := by
  fun_induction rationalRemainder p q hq with
  | case1 p h z ih =>
    rw [ih]
    rw [polySub_eq, polyMul_eq]
    have hz : q * z %ₘ q = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hq).mpr (dvd_mul_right q _)
    rw [Polynomial.sub_modByMonic, hz, sub_zero]
  | case2 p h =>
    by_cases hp : p = 0
    · simp [hp]
    · have hd : p.degree < q.degree := lt_of_not_ge (fun hd => h ⟨hd, fun hz => hp ((polyIsZero_iff p).mp hz)⟩)
      exact (Polynomial.modByMonic_eq_self_iff hq).mpr hd |>.symm

end AlgebraicInput
end EffectiveBasis
end FairInventories
