import FairInventories.IntegerLinear

namespace FairInventories.IntegerLinear

namespace Formula

def yes {n} : Formula n := atom (.ge (.const 0))
def no {n} : Formula n := not yes

@[simp] theorem eval_yes {n} (x : Fin n → ℕ) : yes.eval x := by simp [yes,eval,Atom.Holds]
@[simp] theorem eval_no {n} (x : Fin n → ℕ) : ¬ no.eval x := by simp [no,eval_yes,eval]

def all {n} : List (Formula n) → Formula n
  | [] => yes
  | p :: ps => and p (all ps)

def any {n} : List (Formula n) → Formula n
  | [] => no
  | p :: ps => or p (any ps)

theorem eval_all {n} (l : List (Formula n)) (x : Fin n → ℕ) : (all l).eval x ↔ ∀ p ∈ l, p.eval x := by
  induction l with | nil => simp [all] | cons a l ih => simp [all,eval,ih]
theorem eval_any {n} (l : List (Formula n)) (x : Fin n → ℕ) : (any l).eval x ↔ ∃ p ∈ l, p.eval x := by
  induction l with | nil => simp [any] | cons a l ih => simp [any,eval,ih]

def eqT {n} (t u : Term n) : Formula n :=
  and (atom (.ge (t.plus (u.mul (-1))))) (atom (.ge (u.plus (t.mul (-1)))))

@[simp] theorem eval_eqT {n} (t u : Term n) (x : Fin n → ℕ) :
    (eqT t u).eval x ↔ t.val x = u.val x := by simp [eqT,eval,Atom.Holds]; omega

def withBlock (n : ℕ) : (b : ℕ) → (Fin b → ℕ) → (Fin n → ℕ) → (Fin (n+b) → ℕ)
  | 0, _, x => x
  | b+1, y, x => Fin.cons (y 0) (withBlock n b (Fin.tail y) x)

def existsBlock {n : ℕ} : (b : ℕ) → Formula (n+b) → Formula n
  | 0, f => f
  | b+1, f => existsBlock b (.ex f)

theorem existsBlock_spec {n} (b) (f : Formula (n+b)) (x : Fin n → ℕ) :
    (existsBlock b f).eval x ↔ ∃ y, f.eval (withBlock n b y x) := by
  induction b with
  | zero => simp [existsBlock,withBlock]
  | succ b ih =>
    rw [existsBlock,ih]
    change (∃ y i, f.eval (Fin.cons i (withBlock n b y x))) ↔ _
    constructor
    · rintro ⟨y,i,hy⟩; exact ⟨Fin.cons i y,by simpa [withBlock] using hy⟩
    · rintro ⟨y,hy⟩; exact ⟨Fin.tail y,y 0,hy⟩

def boundIx (n : ℕ) : (b : ℕ) → Fin b → Fin (n+b)
  | 0 => Fin.elim0
  | b+1 => Fin.cases 0 (fun j => (boundIx n b j).succ)

def freeIx {n : ℕ} : (b : ℕ) → Fin n → Fin (n+b)
  | 0, i => i
  | b+1, i => (freeIx b i).succ

@[simp] theorem withBlock_bound {n b} (y : Fin b → ℕ) (x : Fin n → ℕ) (i : Fin b) :
    withBlock n b y x (boundIx n b i) = y i := by
  induction b with
  | zero => exact i.elim0
  | succ b ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih _ i

@[simp] theorem withBlock_free {n b} (y : Fin b → ℕ) (x : Fin n → ℕ) (i : Fin n) :
    withBlock n b y x (freeIx b i) = x i := by
  induction b with | zero => rfl | succ b ih => exact ih _

end Formula

namespace Term

def sumList {n} : List (Term n) → Term n
  | [] => const 0
  | t :: ts => plus t (sumList ts)

@[simp] theorem val_sumList {n} (l : List (Term n)) (x : Fin n → ℕ) :
    (sumList l).val x = (l.map (fun t => t.val x)).sum := by
  induction l with | nil => simp [sumList] | cons t l ih => simp [sumList,ih]

def sumFin {n t} (f : Fin t → Term n) : Term n := sumList (List.ofFn f)

@[simp] theorem val_sumFin {n t} (f : Fin t → Term n) (x : Fin n → ℕ) :
    (sumFin f).val x = ∑ i, (f i).val x := by simp [sumFin,List.map_ofFn,List.sum_ofFn,Function.comp_def]

end Term
end FairInventories.IntegerLinear
