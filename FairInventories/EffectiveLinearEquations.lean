import FairInventories.LinearSyntax

namespace FairInventories
namespace EffectiveBasis

open scoped BigOperators
open IntegerLinear

/-- Existentially close a linear formula. -/
def closeLinearFormula : {n : ℕ} → Formula n → Formula 0
  | 0, f => f
  | n + 1, f => closeLinearFormula (Formula.ex f)

theorem closeLinearFormula_spec {n : ℕ} (f : Formula n) :
    (closeLinearFormula f).eval Fin.elim0 ↔ ∃ x : Fin n → ℕ, f.eval x := by
  induction n with
  | zero =>
    constructor
    · intro h; exact ⟨Fin.elim0, h⟩
    · rintro ⟨x, hx⟩
      have he : x = Fin.elim0 := funext fun i => i.elim0
      simpa only [closeLinearFormula, he] using hx
  | succ n ih =>
    rw [closeLinearFormula, ih]
    constructor
    · rintro ⟨x, h⟩
      obtain ⟨i, hi⟩ := h
      exact ⟨Fin.cons i x, hi⟩
    · rintro ⟨x, hx⟩
      exact ⟨Fin.tail x, x 0, by simpa using hx⟩

def integerEquationTerm {t : ℕ} (a : Fin t → ℤ) : Term (t + t) :=
  Term.sumFin fun j =>
    ((Term.var (Fin.castAdd t j)).mul (a j)).plus
      ((Term.var (Fin.natAdd t j)).mul (-a j))

def signedVariables {t : ℕ} (x : Fin (t + t) → ℕ) : Fin t → ℤ :=
  fun j => (x (Fin.castAdd t j) : ℤ) - x (Fin.natAdd t j)

theorem integerEquationTerm_val {t : ℕ} (a : Fin t → ℤ) (x : Fin (t + t) → ℕ) :
    (integerEquationTerm a).val x = ∑ j, a j * signedVariables x j := by
  simp only [integerEquationTerm, Term.val_sumFin, Term.val_plus, Term.val_mul, Term.val_var]
  apply Finset.sum_congr rfl
  intro j _
  dsimp [signedVariables]
  ring

def integerSystemFormula {d t : ℕ} (M : Fin d → Fin t → ℤ) (b : Fin d → ℤ) : Formula (t + t) :=
  Formula.all (List.ofFn fun i => Formula.eqT (integerEquationTerm (M i)) (Term.const (b i)))

theorem integerSystemFormula_spec {d t : ℕ} (M : Fin d → Fin t → ℤ) (b : Fin d → ℤ)
    (x : Fin (t + t) → ℕ) :
    (integerSystemFormula M b).eval x ↔ ∀ i, ∑ j, M i j * signedVariables x j = b i := by
  simp only [integerSystemFormula, Formula.eval_all, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, Formula.eval_eqT, Term.val_const, integerEquationTerm_val]

/-- Integer linear feasibility via the verified Presburger compiler. -/
def decideIntegerEquations {d t : ℕ} (M : Fin d → Fin t → ℤ) (b : Fin d → ℤ) :
    Decidable (∃ y : Fin t → ℤ, ∀ i, ∑ j, M i j * y j = b i) := by
  let f := closeLinearFormula (integerSystemFormula M b)
  letI := Formula.decideEval f Fin.elim0
  apply decidable_of_iff (f.eval Fin.elim0)
  rw [closeLinearFormula_spec]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨signedVariables x, (integerSystemFormula_spec M b x).mp hx⟩
  · rintro ⟨y, hy⟩
    let x : Fin (t + t) → ℕ := Fin.append (fun j => (y j).toNat) (fun j => (-y j).toNat)
    refine ⟨x, (integerSystemFormula_spec M b x).mpr ?_⟩
    have hx : signedVariables x = y := by
      ext j
      simp only [signedVariables, x, Fin.append_left, Fin.append_right]
      exact Int.toNat_sub_toNat_neg _
    simpa only [hx] using hy


def equationDenominator {t : ℕ} (a : Fin t → ℚ) (b : ℚ) : ℕ := b.den * ∏ j, (a j).den

theorem equationDenominator_pos {t : ℕ} (a : Fin t → ℚ) (b : ℚ) : 0 < equationDenominator a b :=
  Nat.mul_pos b.den_pos (Finset.prod_pos fun j _ => (a j).den_pos)

def clearRational (D : ℕ) (q : ℚ) : ℤ := q.num * ((D / q.den : ℕ) : ℤ)

theorem clearRational_cast (D : ℕ) (q : ℚ) (hq : q.den ∣ D) :
    (clearRational D q : ℚ) = (D : ℚ) * q := by
  have hD : (D : ℚ) = (q.den : ℚ) * ((D / q.den : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hq).symm
  simp only [clearRational, Int.cast_mul, Int.cast_natCast]
  rw [hD]
  have hh := Rat.mul_den_eq_num q
  nlinarith

theorem equation_denominator_dvd {t : ℕ} (a : Fin t → ℚ) (b : ℚ) :
    b.den ∣ equationDenominator a b ∧ ∀ j, (a j).den ∣ equationDenominator a b := by
  constructor
  · exact dvd_mul_right _ _
  · intro j
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j => (a j).den) (Finset.mem_univ j)) _

theorem rational_equation_iff_cleared {t : ℕ} (a : Fin t → ℚ) (b : ℚ) (x : Fin t → ℤ) :
    (∑ j, a j * (x j : ℚ)) = b ↔
      (∑ j, clearRational (equationDenominator a b) (a j) * x j) = clearRational (equationDenominator a b) b := by
  let D := equationDenominator a b
  have hd := equation_denominator_dvd a b
  have hn : (D : ℚ) ≠ 0 := by exact_mod_cast (equationDenominator_pos a b).ne'
  have hsum : ((∑ j, clearRational D (a j) * x j : ℤ) : ℚ) =
      (D : ℚ) * ∑ j, a j * (x j : ℚ) := by
    simp only [Int.cast_sum, Int.cast_mul, clearRational_cast D _ (hd.2 _), Finset.mul_sum, mul_assoc]
  constructor
  · intro hx
    apply (Int.cast_injective (α := ℚ))
    rw [hsum, clearRational_cast D b hd.1, hx]
  · intro hx
    have hh := congrArg (fun z : ℤ => (z : ℚ)) hx
    rw [hsum, clearRational_cast D b hd.1] at hh
    exact mul_left_cancel₀ hn hh

/-- Exact feasibility for rational linear equations with integer unknowns. -/
def decideRationalEquations {d t : ℕ} (M : Fin d → Fin t → ℚ) (b : Fin d → ℚ) :
    Decidable (∃ y : Fin t → ℤ, ∀ i, (∑ j, M i j * (y j : ℚ)) = b i) := by
  let M' : Fin d → Fin t → ℤ := fun i j => clearRational (equationDenominator (M i) (b i)) (M i j)
  let b' : Fin d → ℤ := fun i => clearRational (equationDenominator (M i) (b i)) (b i)
  letI := decideIntegerEquations M' b'
  apply decidable_of_iff (∃ y : Fin t → ℤ, ∀ i, (∑ j, M' i j * y j) = b' i)
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, fun i => (rational_equation_iff_cleared (M i) (b i) y).mpr (hy i)⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, fun i => (rational_equation_iff_cleared (M i) (b i) y).mp (hy i)⟩


def integerInequalityFormula {d t : ℕ} (M : Fin d → Fin t → ℤ) (b : Fin d → ℤ) : Formula (t + t) :=
  Formula.all (List.ofFn fun i => Formula.atom (.ge ((Term.const (b i)).plus ((integerEquationTerm (M i)).mul (-1)))))

theorem integerInequalityFormula_spec {d t : ℕ} (M : Fin d → Fin t → ℤ) (b : Fin d → ℤ)
    (x : Fin (t + t) → ℕ) :
    (integerInequalityFormula M b).eval x ↔ ∀ i, (∑ j, M i j * signedVariables x j) ≤ b i := by
  simp only [integerInequalityFormula, Formula.eval_all, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, Formula.eval, Atom.Holds, Term.val_plus, Term.val_const, Term.val_mul,
    integerEquationTerm_val]
  apply forall_congr'
  intro i
  omega

def decideIntegerInequalities {d t : ℕ} (M : Fin d → Fin t → ℤ) (b : Fin d → ℤ) :
    Decidable (∃ y : Fin t → ℤ, ∀ i, (∑ j, M i j * y j) ≤ b i) := by
  let f := closeLinearFormula (integerInequalityFormula M b)
  letI := Formula.decideEval f Fin.elim0
  apply decidable_of_iff (f.eval Fin.elim0)
  rw [closeLinearFormula_spec]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨signedVariables x, (integerInequalityFormula_spec M b x).mp hx⟩
  · rintro ⟨y, hy⟩
    let x : Fin (t + t) → ℕ := Fin.append (fun j => (y j).toNat) (fun j => (-y j).toNat)
    refine ⟨x, (integerInequalityFormula_spec M b x).mpr ?_⟩
    have hx : signedVariables x = y := by
      ext j
      simp only [signedVariables, x, Fin.append_left, Fin.append_right]
      exact Int.toNat_sub_toNat_neg _
    simpa only [hx] using hy

def latticeDifferenceMatrix {m t : ℕ} (w : Fin t → ℤ) : Fin (m * m) → Fin (m * t) → ℤ :=
  fun r j => w (finProdFinEquiv.symm j).2 *
    ((if (finProdFinEquiv.symm j).1 = (finProdFinEquiv.symm r).2 then 1 else 0) -
     (if (finProdFinEquiv.symm j).1 = (finProdFinEquiv.symm r).1 then 1 else 0))

theorem latticeDifferenceMatrix_val {m t : ℕ} (w : Fin t → ℤ) (x : Fin (m * t) → ℤ) (a b : Fin m) :
    (∑ j, latticeDifferenceMatrix w (finProdFinEquiv (a, b)) j * x j) =
      ∑ j : Fin t, w j * (x (finProdFinEquiv (b, j)) - x (finProdFinEquiv (a, j))) := by
  rw [← (finProdFinEquiv : Fin m × Fin t ≃ Fin (m * t)).sum_comp]
  simp only [latticeDifferenceMatrix, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [mul_sub, sub_mul, mul_ite, ite_mul, Finset.sum_sub_distrib]

def decideLatticeDifferences {m t : ℕ} (w : Fin t → ℤ) (c : Fin m → Fin m → ℤ) :
    Decidable (∃ x : Fin m → Fin t → ℤ,
      ∀ a b, (∑ j, w j * (x b j - x a j)) ≤ c a b) := by
  let M : Fin (m * m) → Fin (m * t) → ℤ := latticeDifferenceMatrix w
  let bounds : Fin (m * m) → ℤ := fun r => c (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2
  letI := decideIntegerInequalities M bounds
  apply decidable_of_iff (∃ y : Fin (m * t) → ℤ, ∀ i, (∑ j, M i j * y j) ≤ bounds i)
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨fun a j => y (finProdFinEquiv (a, j)), fun a b => by
      simpa only [M, latticeDifferenceMatrix_val, bounds, Equiv.symm_apply_apply] using hy (finProdFinEquiv (a, b))⟩
  · rintro ⟨x, hx⟩
    let y : Fin (m * t) → ℤ := fun j => x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
    refine ⟨y, fun i => ?_⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv : Fin m × Fin m ≃ Fin (m * m)).surjective i
    simpa only [M, latticeDifferenceMatrix_val, bounds, y, Equiv.symm_apply_apply] using hx a b

end EffectiveBasis
end FairInventories
