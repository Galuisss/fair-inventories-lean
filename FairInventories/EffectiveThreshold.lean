import FairInventories.CoverCode
import FairInventories.Basic

namespace FairInventories.IntegerLinear

namespace Term

def rename {n m} (f : Fin n → Fin m) (t : Term n) : Term m :=
  (const t.constant).plus (sumFin fun i => (var (f i)).mul (t.coef i))

@[simp] theorem val_rename {n m} (f : Fin n → Fin m) (t : Term n) (x : Fin m → ℕ) :
    (t.rename f).val x = t.val (x ∘ f) := by simp only [rename,val_plus,val_const,val_sumFin,val_mul,val_var]; rfl

end Term

namespace Formula

def rename {n m} (f : Fin n → Fin m) (p : Formula n) : Formula m :=
  match p with
  | .atom (.ge t) => .atom (.ge (t.rename f))
  | .atom (.dvd d t) => .atom (.dvd d (t.rename f))
  | .and p q => .and (p.rename f) (q.rename f)
  | .or p q => .or (p.rename f) (q.rename f)
  | .not p => .not (p.rename f)
  | .ex p => .ex (p.rename (Fin.cases 0 (fun j => (f j).succ)))

theorem eval_rename {n m} (f : Fin n → Fin m) (p : Formula n) (x : Fin m → ℕ) :
    (p.rename f).eval x ↔ p.eval (x ∘ f) := by
  induction p generalizing m with
  | atom a => cases a <;> simp [rename,eval,Atom.Holds]
  | and _ _ hp hq => simp [rename,eval,hp,hq]
  | or _ _ hp hq => simp [rename,eval,hp,hq]
  | not _ hp => simp [rename,eval,hp]
  | ex p hp =>
    simp only [rename,eval]
    apply exists_congr; intro i
    rw [hp]
    have hh : Fin.cons i x ∘ Fin.cases 0 (fun j => (f j).succ) = Fin.cons i (x ∘ f) := by
      funext j; cases j using Fin.cases <;> rfl
    rw [hh]

end Formula

namespace Minimum

variable {t : ℕ}

/-- One free variable is the proposed threshold. -/
def works (P : Formula t) (H : Finset (Fin t)) : Formula 1 :=
  .not (.existsBlock t (.and (.not (P.rename (Formula.boundIx 1 t)))
    (.all (List.ofFn fun z => if z ∈ H then
      .atom (.ge ((Term.var (Formula.boundIx 1 t z)).plus ((Term.var (Formula.freeIx t 0)).mul (-1))))
      else .yes))))

theorem works_spec (P : Formula t) (H : Finset (Fin t)) (s : Fin 1 → ℕ) :
    (works P H).eval s ↔ ∀ k, (∀ z ∈ H, s 0 ≤ k z) → P.eval k := by
  classical
  have guard (k : Fin t → ℕ) : (Formula.all (List.ofFn fun z => if z ∈ H then
      Formula.atom (.ge ((Term.var (Formula.boundIx 1 t z)).plus ((Term.var (Formula.freeIx t 0)).mul (-1))))
      else Formula.yes)).eval (Formula.withBlock 1 t k s) ↔ ∀ z ∈ H, s 0 ≤ k z := by
    simp only [Formula.eval_all,List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff]
    constructor
    · intro h z hz; have hh := h z; simp [hz,Formula.eval,Atom.Holds] at hh; omega
    · intro h z; by_cases hz : z ∈ H
      · simp [hz,Formula.eval,Atom.Holds]; have := h z hz; omega
      · simp [hz]
  unfold works
  simp only [Formula.eval,Formula.existsBlock_spec,Formula.eval_rename,guard]
  have he (k : Fin t → ℕ) : Formula.withBlock 1 t k s ∘ Formula.boundIx 1 t = k :=
    funext fun i => Formula.withBlock_bound _ _ i
  simp only [he]; grind

private def Passes (P : Formula t) (H : Finset (Fin t)) (M : ℕ) :=
  (works P H).eval (fun _ => M)

private instance (P : Formula t) (H : Finset (Fin t)) (M : ℕ) : Decidable (Passes P H M) :=
  (works P H).decideEval _

private theorem exists_spec (P : Formula t) (H : Finset (Fin t)) :
    (Formula.ex (works P H)).eval Fin.elim0 ↔ ∃ M, Passes P H M := by
  change (∃ M, (works P H).eval (Fin.cons M Fin.elim0)) ↔ _
  apply exists_congr; intro M
  have he : Fin.cons M Fin.elim0 = (fun _ : Fin 1 => M) := by ext i; fin_cases i; rfl
  rw [he]; rfl

/-- Decide sufficiency and, on success, compute the exact least common threshold. -/
def compute (P : Formula t) (H : Finset (Fin t)) : Option ℕ :=
  letI := (Formula.ex (works P H)).decideEval Fin.elim0
  if h : (Formula.ex (works P H)).eval Fin.elim0 then some (Nat.find ((exists_spec P H).mp h)) else none

theorem none_iff (P : Formula t) (H : Finset (Fin t)) :
    compute P H = none ↔ ¬ Sufficient P.eval H := by
  classical
  have hh : (Formula.ex (works P H)).eval Fin.elim0 ↔ Sufficient P.eval H := by
    rw [exists_spec]; apply exists_congr; intro M; exact works_spec _ _ _
  unfold compute
  split <;> grind

theorem some_iff (P : Formula t) (H : Finset (Fin t)) (m : ℕ) :
    compute P H = some m ↔ IsLeast {M | ∀ k, (∀ z ∈ H, M ≤ k z) → P.eval k} m := by
  classical
  unfold compute
  split
  · rename_i h
    let ex := (exists_spec P H).mp h
    have hs (a) : Passes P H a ↔ ∀ k, (∀ z ∈ H, a ≤ k z) → P.eval k := works_spec P H _
    have hmin : IsLeast {M | ∀ k, (∀ z ∈ H, M ≤ k z) → P.eval k} (Nat.find ex) :=
      ⟨(hs _).mp (Nat.find_spec ex), fun j hj => Nat.find_min' ex ((hs j).mpr hj)⟩
    simp only [Option.some.injEq]; exact ⟨fun h => h ▸ hmin,fun h => hmin.unique h⟩
  · rename_i h
    simp only [reduceCtorEq,false_iff]
    intro hl
    exact h ((exists_spec P H).mpr ⟨m,(works_spec P H (fun _ => m)).mpr hl.1⟩)

end Minimum
end FairInventories.IntegerLinear
