import FairInventories.LinearSyntax
import FairInventories.EffectiveAllocation
import FairInventories.Semilinear

namespace FairInventories.SliceCode

open IntegerLinear

variable {n t : ℕ}

private def every {s k : ℕ} (f : Fin s → Formula k) := Formula.all (List.ofFn f)
private theorem eval_every {s k} (f : Fin s → Formula k) (x : Fin k → ℕ) :
    (every f).eval x ↔ ∀ i, (f i).eval x := by simp [every,Formula.eval_all]

private def cell (a : Fin n) (z : Fin t) : Term (t+n*t) :=
  .var (Formula.boundIx t (n*t) (finProdFinEquiv (a,z)))
private def inventory (n : ℕ) (z : Fin t) : Term (t+n*t) := .var (Formula.freeIx (n*t) z)

private def vec (x : Fin n → Fin t → ℕ) (p : Fin (n*t)) : ℕ :=
  x (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

private def unvec (u : Fin (n*t) → ℕ) (a : Fin n) (z : Fin t) := u (finProdFinEquiv (a,z))

private def state (k : Fin t → ℕ) (x : Fin n → Fin t → ℕ) := Formula.withBlock t (n*t) (vec x) k

private theorem cellVal (x : Fin n → Fin t → ℕ) (k : Fin t → ℕ) (a : Fin n) (z : Fin t) :
    (cell a z).val (state k x) = x a z := by simp [cell,state,vec]

private theorem stockVal (x : Fin n → Fin t → ℕ) (k : Fin t → ℕ) (z : Fin t) :
    (inventory n z).val (state k x) = k z := by simp [inventory,state]

private def intPart (w : Fin n → Fin t → ℤ) (i a : Fin n) : Term (t+n*t) :=
  Term.sumFin (fun z => (cell a z).mul (w i z))

private theorem partVal (w : Fin n → Fin t → ℤ) (x : Fin n → Fin t → ℕ) (k : Fin t → ℕ) (i a : Fin n) :
    (intPart w i a).val (state k x) = ∑ z, w i z * x a z := by simp [intPart,cellVal]

/-- Integer test after fixing the outside allocation. Its cutoff for an (i,a,z)
comparison is the floor of the outside advantage plus the value of deleting z. -/
def allocation (J : Finset (Fin t)) (f : Fin n → Fin t → ℕ) (w : Fin n → Fin t → ℤ)
    (cut : Fin n → Fin n → Fin t → ℤ) : Formula (t+n*t) := .and
    (every fun z => Formula.eqT (Term.sumFin fun a => cell a z) (inventory n z)) (.and
    (every fun a => every fun z => if z ∈ J then Formula.yes else Formula.eqT (cell a z) (.const (f a z)))
    (every fun i => every fun a => every fun z => Formula.or (Formula.eqT (cell a z) (.const 0))
      (.atom (.ge (((intPart w i i).plus ((intPart w i a).mul (-1))).plus (.const (cut i a z)))))))

theorem allocation_spec (J : Finset (Fin t)) (f : Fin n → Fin t → ℕ) (w : Fin n → Fin t → ℤ)
    (cut : Fin n → Fin n → Fin t → ℤ) (k : Fin t → ℕ) (x : Fin n → Fin t → ℕ) :
    (allocation J f w cut).eval (state k x) ↔
      Complete x k ∧ (∀ a z, z ∉ J → x a z = f a z) ∧
      ∀ i a z, 0 < x a z → (∑ j, w i j * x a j) - (∑ j, w i j * x i j) ≤ cut i a z := by
  unfold allocation
  simp only [Formula.eval, eval_every,Formula.eval_eqT,Term.val_sumFin,cellVal,stockVal,
    Term.val_const,Atom.Holds,Term.val_plus,Term.val_mul,partVal,Int.natCast_eq_zero]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨fun z => ?_,fun a z hz => ?_,fun i a z hz => ?_⟩
    · exact_mod_cast h₁ z
    · simpa [hz,Formula.eval_eqT,cellVal] using h₂ a z
    · have hh := (h₃ i a z).resolve_left (Nat.ne_of_gt hz); omega
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨fun z => ?_,fun a z => ?_,fun i a z => ?_⟩
    · exact_mod_cast h₁ z
    · by_cases hz : z ∈ J <;> simp [hz,Formula.eval_eqT,cellVal,h₂]
    · by_cases hz : x a z = 0
      · exact Or.inl hz
      · right; have := h₃ i a z (Nat.pos_of_ne_zero hz); omega

theorem exists_allocation_spec (J : Finset (Fin t)) (f : Fin n → Fin t → ℕ) (w : Fin n → Fin t → ℤ)
    (cut : Fin n → Fin n → Fin t → ℤ) (k : Fin t → ℕ) :
    (Formula.existsBlock (n*t) (allocation J f w cut)).eval k ↔
      ∃ x, Complete x k ∧ (∀ a z, z ∉ J → x a z = f a z) ∧
        ∀ i a z, 0 < x a z → (∑ j, w i j * x a j) - (∑ j, w i j * x i j) ≤ cut i a z := by
  rw [Formula.existsBlock_spec]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨unvec y,(allocation_spec ..).mp ?_⟩
    have he : vec (unvec y) = y := funext fun j => congrArg y (finProdFinEquiv.apply_symm_apply j)
    simpa [state,he] using hy
  · rintro ⟨x,hx⟩; exact ⟨vec x,(allocation_spec ..).mpr hx⟩

end FairInventories.SliceCode
