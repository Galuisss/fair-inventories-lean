import Mathlib

namespace FairInventories.IntegerLinear

/-- Integer affine terms over natural-valued variables. -/
structure Term (n : ℕ) where
  constant : ℤ
  coef : Fin n → ℤ

namespace Term

variable {n : ℕ}

def val (t : Term n) (x : Fin n → ℕ) : ℤ := t.constant + ∑ i, t.coef i * x i
def const (b : ℤ) : Term n := ⟨b,fun _ => 0⟩
def plus (t u : Term n) : Term n := ⟨t.constant + u.constant, fun i => t.coef i + u.coef i⟩
def mul (c : ℤ) (t : Term n) : Term n := ⟨c*t.constant, fun i => c*t.coef i⟩
def rest (t : Term (n+1)) : Term n := ⟨t.constant,fun i => t.coef i.succ⟩
def var (j : Fin n) : Term n := ⟨0,fun i => if i = j then 1 else 0⟩

@[simp] theorem val_const (b : ℤ) (x : Fin n → ℕ) : (const b).val x = b := by simp [val,const]
@[simp] theorem val_var (j : Fin n) (x : Fin n → ℕ) : (var j).val x = x j := by simp [val,var,ite_mul]
@[simp] theorem val_plus (t u : Term n) (x : Fin n → ℕ) :
    (plus t u).val x = t.val x + u.val x := by
  simp [plus,val,add_mul,Finset.sum_add_distrib]; ring
@[simp] theorem val_mul (c : ℤ) (t : Term n) (x : Fin n → ℕ) :
    (mul c t).val x = c * t.val x := by simp [mul,val,mul_add,Finset.mul_sum,mul_assoc]

theorem val_cons (t : Term (n+1)) (i : ℕ) (x : Fin n → ℕ) :
    t.val (Fin.cons i x) = t.coef 0 * i + t.rest.val x := by
  simp [val,rest,Fin.sum_univ_succ]; ring

end Term

inductive Atom (n : ℕ) where
  | ge (term : Term n)
  | dvd (modulus : ℕ+) (term : Term n)

namespace Atom

variable {n : ℕ}

def Holds (x : Fin n → ℕ) : Atom n → Prop
  | ge t => 0 ≤ t.val x
  | dvd m t => (m : ℤ) ∣ t.val x

instance (x : Fin n → ℕ) (a : Atom n) : Decidable (Holds x a) := by
  cases a <;> unfold Holds <;> infer_instance

def period : Atom n → ℕ
  | ge _ => 1
  | dvd m _ => m

theorem period_pos (a : Atom n) : 0 < a.period := by
  cases a with
  | ge => exact Nat.zero_lt_one
  | dvd m _ => exact m.property

/-- Substitute `num / a` for the first variable and clear the positive denominator. -/
def substFirst (a : ℕ+) (num : Term n) : Atom (n+1) → Atom n
  | ge t => ge ((num.mul (t.coef 0)).plus (t.rest.mul a))
  | dvd d t => dvd (a*d) ((num.mul (t.coef 0)).plus (t.rest.mul a))

theorem substFirst_iff (a : ℕ+) (num : Term n) (x : Fin n → ℕ) (i : ℕ)
    (hi : (a : ℤ) * i = num.val x) (b : Atom (n+1)) :
    (substFirst a num b).Holds x ↔ b.Holds (Fin.cons i x) := by
  have ha : (0 : ℤ) < a := by exact_mod_cast a.property
  have h (t : Term (n+1)) :
      ((num.mul (t.coef 0)).plus (t.rest.mul a)).val x = (a : ℤ) * t.val (Fin.cons i x) := by
    rw [Term.val_plus,Term.val_mul,Term.val_mul,← hi,Term.val_cons]; ring
  cases b with
  | ge t => simpa only [substFirst,Holds,h,mul_nonneg_iff_of_pos_left ha]
  | dvd d t =>
    change ((a*d : ℕ+) : ℤ) ∣ _ ↔ _
    rw [h]; change ((a : ℤ)*d) ∣ (a : ℤ)*_ ↔ _
    exact Int.mul_dvd_mul_iff_left ha.ne'

end Atom

abbrev Clause (n : ℕ) := List (Atom n)
abbrev DNF (n : ℕ) := List (Clause n)

def satisfies {n : ℕ} (x : Fin n → ℕ) (c : Clause n) : Prop := ∀ a ∈ c, a.Holds x
def accepts {n : ℕ} (x : Fin n → ℕ) (d : DNF n) : Prop := ∃ c ∈ d, satisfies x c

private def modulus {n : ℕ} (c : Clause n) := c.foldr (fun a m => Nat.lcm a.period m) 1

private theorem modulus_pos {n} (c : Clause n) : 0 < modulus c := by
  induction c with
  | nil => exact Nat.zero_lt_one
  | cons a c ih => exact Nat.lcm_pos a.period_pos ih

private theorem divides_modulus {n} (c : Clause n) (a : Atom n) (ha : a ∈ c) : a.period ∣ modulus c := by
  induction c with
  | nil => simp at ha
  | cons b c ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · exact Nat.dvd_lcm_left _ _
    · exact (ih h).trans (Nat.dvd_lcm_right _ _)

/-- If a solution exists, one lower bound has bounded slack at the least
solution. Divisibility tests are invariant on subtracting the common period. -/
private theorem tight_bound {n : ℕ} (c : Clause (n+1)) (x : Fin n → ℕ)
    (h : ∃ i, satisfies (Fin.cons i x) c) :
    ∃ (t : Term (n+1)) (i : ℕ), Atom.ge t ∈ Atom.ge (Term.var 0) :: c ∧
      0 < t.coef 0 ∧ satisfies (Fin.cons i x) c ∧
      0 ≤ t.val (Fin.cons i x) ∧ t.val (Fin.cons i x) < t.coef 0 * modulus c := by
  classical
  let i := Nat.find h
  let P := modulus c
  have hp : 0 < P := modulus_pos c
  have hi : satisfies (Fin.cons i x) c := Nat.find_spec h
  by_cases hl : i < P
  · exact ⟨Term.var 0,i,List.mem_cons_self,by simp [Term.var],hi,by simp,
      by simpa [Term.var,Term.val,Fin.sum_univ_succ,P] using (show (i : ℤ) < P by exact_mod_cast hl)⟩
  have hpi : P ≤ i := Nat.le_of_not_gt hl
  have hj : ¬ satisfies (Fin.cons (i-P) x) c := Nat.find_min h (show i-P < i by omega)
  unfold satisfies at hj; push Not at hj
  obtain ⟨b,hb,hbad⟩ := hj
  have good := hi b hb
  have rel (t : Term (n+1)) :
      t.val (Fin.cons (i-P) x) = t.val (Fin.cons i x) - t.coef 0 * (P : ℤ) := by
    simp only [Term.val_cons,Nat.cast_sub hpi]; ring
  cases b with
  | dvd d t =>
    change ¬ ((d : ℤ) ∣ t.val (Fin.cons (i-P) x)) at hbad
    change (d : ℤ) ∣ t.val (Fin.cons i x) at good
    have hd : (d : ℕ) ∣ P := divides_modulus c (.dvd d t) hb
    rw [rel] at hbad
    exact (hbad (dvd_sub good (dvd_mul_of_dvd_right (by exact_mod_cast hd) _))).elim
  | ge t =>
    change ¬ 0 ≤ t.val (Fin.cons (i-P) x) at hbad
    change 0 ≤ t.val (Fin.cons i x) at good
    rw [rel] at hbad
    have hpos : 0 < t.coef 0 := by
      by_contra! hn
      have hh : t.coef 0 * (P : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn (by positivity)
      omega
    exact ⟨t,i,List.mem_cons_of_mem _ hb,hpos,hi,good,by change _ < _ * (P : ℤ); omega⟩

private def branch {n} (c : Clause (n+1)) (a : ℕ+) (u : Term n) : Clause n :=
  .ge u :: .dvd a u :: c.map (Atom.substFirst a u)

private theorem branch_iff {n} (c : Clause (n+1)) (a : ℕ+) (u : Term n) (x : Fin n → ℕ) :
    satisfies x (branch c a u) ↔ ∃ i : ℕ, (a : ℤ)*i = u.val x ∧ satisfies (Fin.cons i x) c := by
  constructor
  · intro hb
    have hp : 0 ≤ u.val x := hb _ (List.mem_cons_self)
    have hd : (a : ℤ) ∣ u.val x := hb (.dvd a u) (by simp [branch])
    obtain ⟨i,hi⟩ := hd
    have hi' : 0 ≤ i := nonneg_of_mul_nonneg_right (hi ▸ hp) (by exact_mod_cast a.property : 0 < (a : ℤ))
    have hi'' : (a : ℤ) * i.toNat = u.val x := by rw [Int.toNat_of_nonneg hi',← hi]
    refine ⟨i.toNat,hi'',?_⟩
    intro b hbc
    apply (Atom.substFirst_iff a u x _ hi'' b).mp
    exact hb _ (by simp [branch,List.mem_map_of_mem hbc])
  · rintro ⟨i,hi,hh⟩ b hb
    simp only [branch,List.mem_cons,List.mem_map] at hb
    rcases hb with rfl | rfl | ⟨b,hb,rfl⟩
    · change 0 ≤ u.val x; rw [← hi]; positivity
    · exact ⟨(i : ℤ),hi.symm⟩
    · exact (Atom.substFirst_iff a u x i hi b).mpr (hh b hb)

private def candidates {n} (c : Clause (n+1)) : Atom (n+1) → DNF n
  | .dvd _ _ => []
  | .ge t =>
    if h : 0 < t.coef 0 then
      let a : ℕ+ := ⟨(t.coef 0).toNat,by omega⟩
      (List.range (a.val * modulus c)).map fun (s : ℕ) => branch c a ((Term.const (s : ℤ)).plus (t.rest.mul (-1)))
    else []

def eliminate {n} (c : Clause (n+1)) : DNF n := (.ge (Term.var 0) :: c).flatMap (candidates c)

theorem eliminate_spec {n} (c : Clause (n+1)) (x : Fin n → ℕ) :
    accepts x (eliminate c) ↔ ∃ i, satisfies (Fin.cons i x) c := by
  constructor
  · rintro ⟨d,hd,hs⟩
    obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hd
    cases b with
    | dvd => simp [candidates] at hb
    | ge t =>
      by_cases h : 0 < t.coef 0
      · simp only [candidates,dite_eq_left h,List.mem_map] at hb
        obtain ⟨s,_,rfl⟩ := hb
        obtain ⟨i,_,hi⟩ := (branch_iff ..).mp hs
        exact ⟨i,hi⟩
      · simp [candidates,h] at hb
  · intro h
    obtain ⟨t,i,ht,hpos,hi,h₀,h₁⟩ := tight_bound c x h
    let a : ℕ+ := ⟨(t.coef 0).toNat,by omega⟩
    let s := (t.val (Fin.cons i x)).toNat
    have hs : (s : ℤ) = t.val (Fin.cons i x) := Int.toNat_of_nonneg h₀
    have ha : (a : ℤ) = t.coef 0 := Int.toNat_of_nonneg hpos.le
    have hslt : s < a.val * modulus c := by
      exact_mod_cast (show (s : ℤ) < (a.val : ℤ) * modulus c by rwa [hs,ha])
    let u := (Term.const (s : ℤ)).plus (t.rest.mul (-1))
    refine ⟨branch c a u, List.mem_flatMap.mpr ⟨.ge t,ht,?_⟩, (branch_iff ..).mpr ⟨i,?_,hi⟩⟩
    · simp only [candidates,dite_eq_left hpos,List.mem_map]
      exact ⟨s,List.mem_range.mpr hslt,rfl⟩
    · simp [u,Term.val_cons,hs,ha]

private def negAtom {n} : Atom n → DNF n
  | .ge t => [[.ge ((t.mul (-1)).plus (.const (-1)))]]
  | .dvd d t => (List.range (d.val-1)).map fun s => [.dvd d (t.plus (.const (-((s+1 : ℕ) : ℤ))))]

private theorem negAtom_spec {n} (b : Atom n) (x : Fin n → ℕ) :
    accepts x (negAtom b) ↔ ¬ b.Holds x := by
  cases b with
  | ge t => simp [accepts,satisfies,negAtom,Atom.Holds]; omega
  | dvd d t =>
    have hd : (0 : ℤ) < d := by exact_mod_cast d.property
    simp [accepts,satisfies,negAtom,Atom.Holds]
    constructor
    · rintro ⟨s,hs,hh⟩ hdiv
      have hx : (d : ℤ) ∣ (s+1 : ℤ) := by
        convert dvd_sub hdiv hh using 1; ring
      have hle := Int.le_of_dvd (by omega : 0 < (s+1 : ℤ)) hx
      omega
    · intro hdiv
      let r := t.val x % (d : ℤ)
      have hr0 : 0 ≤ r := Int.emod_nonneg _ hd.ne'
      have hr : r ≠ 0 := by exact fun hh => hdiv (Int.dvd_of_emod_eq_zero hh)
      have hr' : r < (d : ℤ) := Int.emod_lt_of_pos _ hd
      let s := r.toNat - 1
      have hs : (s : ℤ) + 1 = r := by dsimp [s]; omega
      refine ⟨s,by dsimp [s]; omega,?_⟩
      have : (d : ℤ) ∣ t.val x - t.val x % (d : ℤ) := Int.dvd_self_sub_emod
      convert this using 1; dsimp only [r] at hs; omega

def orD {n} (a b : DNF n) : DNF n := a ++ b
def andD {n} (a b : DNF n) : DNF n := a.flatMap fun c => b.map fun d => c ++ d

private theorem orD_spec {n} (x : Fin n → ℕ) (a b : DNF n) :
    accepts x (orD a b) ↔ accepts x a ∨ accepts x b := by
  simp [accepts,orD]; grind

private theorem andD_spec {n} (x : Fin n → ℕ) (a b : DNF n) :
    accepts x (andD a b) ↔ accepts x a ∧ accepts x b := by
  simp [accepts,andD,satisfies]; grind

private def notClause {n} (c : Clause n) : DNF n := c.flatMap negAtom

private theorem notClause_spec {n} (x : Fin n → ℕ) (c : Clause n) :
    accepts x (notClause c) ↔ ¬ satisfies x c := by
  classical
  simp only [accepts,notClause,List.mem_flatMap,satisfies,not_forall]
  constructor
  · rintro ⟨d,⟨a,ha,had⟩,hs⟩
    exact ⟨a,ha,(negAtom_spec a x).mp ⟨d,had,hs⟩⟩
  · rintro ⟨a,ha,hn⟩
    obtain ⟨d,hd,hs⟩ := (negAtom_spec a x).mpr hn
    exact ⟨d,⟨a,ha,hd⟩,hs⟩

/-- Discard constant literals before computing Cartesian products of clauses. -/
private def constantTest {n} : Atom n → Option Bool
  | .ge t => if ∀ i, t.coef i = 0 then some (decide (0 ≤ t.constant)) else none
  | .dvd m t => if m.val = 1 then some true else
      if ∀ i, t.coef i = 0 then some (decide ((m : ℤ) ∣ t.constant)) else none

private theorem constantTest_spec {n} (a : Atom n) {b : Bool} (h : constantTest a = some b)
    (x : Fin n → ℕ) : a.Holds x ↔ b = true := by
  cases a with
  | ge t => simp only [constantTest] at h; split at h <;> simp_all [Atom.Holds,Term.val] <;> simp [← h]
  | dvd m t =>
    dsimp only [constantTest] at h
    split at h
    · rename_i hm
      have hi : (m : ℤ) = 1 := by exact_mod_cast hm
      simp_all [Atom.Holds]
    · split at h <;> simp_all [Atom.Holds,Term.val] <;> simp [← h]

private def trimClause {n} : Clause n → Option (Clause n)
  | [] => some []
  | a :: c => match constantTest a with
    | some false => none
    | some true => trimClause c
    | none => (trimClause c).map (a :: ·)

private theorem trimClause_spec {n} (c : Clause n) (x : Fin n → ℕ) :
    (∃ d, trimClause c = some d ∧ satisfies x d) ↔ satisfies x c := by
  induction c with
  | nil => simp [trimClause,satisfies]
  | cons a c ih =>
    rw [show satisfies x (a :: c) ↔ a.Holds x ∧ satisfies x c by simp [satisfies]]
    cases h : constantTest a with
    | none =>
      cases ht : trimClause c with
      | none => simp [ht] at ih; simp [trimClause,h,ht,ih]
      | some d => simp [ht] at ih; simp [trimClause,h,ht,satisfies] at *; grind
    | some b => cases b <;> simp [trimClause,h,constantTest_spec a h x,ih]

private def trim {n} (d : DNF n) : DNF n :=
  let l := d.filterMap trimClause
  if l.any List.isEmpty then [[]] else l

private theorem trim_spec {n} (d : DNF n) (x : Fin n → ℕ) : accepts x (trim d) ↔ accepts x d := by
  have hl : accepts x (d.filterMap trimClause) ↔ accepts x d := by
    simp only [accepts,List.mem_filterMap]
    constructor
    · rintro ⟨b,⟨c,hc,ht⟩,hs⟩; exact ⟨c,hc,(trimClause_spec c x).mp ⟨b,ht,hs⟩⟩
    · rintro ⟨c,hc,hs⟩; obtain ⟨b,ht,hb⟩ := (trimClause_spec c x).mpr hs
      exact ⟨b,⟨c,hc,ht⟩,hb⟩
  dsimp only [trim]
  split
  · rename_i h
    obtain ⟨c,hc,he⟩ := List.any_eq_true.mp h
    have hnil : c = [] := List.isEmpty_iff.mp he
    subst c
    have ha := hl.mp ⟨[],hc,by simp [satisfies]⟩
    simp [accepts,satisfies] at ha ⊢
    exact ha
  · exact hl

def notD {n} : DNF n → DNF n
  | [] => [[]]
  | c :: d => trim (andD (trim (notClause c)) (notD d))

theorem notD_spec {n} (x : Fin n → ℕ) (d : DNF n) : accepts x (notD d) ↔ ¬ accepts x d := by
  induction d with
  | nil => simp [notD,accepts,satisfies]
  | cons c d ih =>
    rw [notD,trim_spec,andD_spec,trim_spec,notClause_spec,ih]; simp [accepts]

inductive Formula : ℕ → Type
  | atom {n} (a : Atom n) : Formula n
  | and {n} (p q : Formula n) : Formula n
  | or {n} (p q : Formula n) : Formula n
  | not {n} (p : Formula n) : Formula n
  | ex {n} (p : Formula (n+1)) : Formula n

namespace Formula

def eval {n} (p : Formula n) (x : Fin n → ℕ) : Prop :=
  match p with
  | .atom a => a.Holds x
  | .and a b => eval a x ∧ eval b x
  | .or a b => eval a x ∨ eval b x
  | .not a => ¬ eval a x
  | .ex a => ∃ i, eval a (Fin.cons i x)

def compile {n} : Formula n → DNF n
  | .atom a => trim [[a]]
  | .and a b => trim (andD (compile a) (compile b))
  | .or a b => trim (orD (compile a) (compile b))
  | .not a => notD (compile a)
  | .ex a => trim ((compile a).flatMap eliminate)

theorem compile_spec {n} (p : Formula n) (x : Fin n → ℕ) : accepts x p.compile ↔ p.eval x := by
  induction p with
  | atom a => rw [compile,trim_spec]; simp [accepts,satisfies,eval]
  | and a b ha hb => rw [compile,trim_spec,andD_spec,ha,hb,eval]
  | or a b ha hb => rw [compile,trim_spec,orD_spec,ha,hb,eval]
  | not a ha => rw [compile,notD_spec,ha,eval]
  | ex a ha =>
    rw [compile,trim_spec]
    change (∃ c ∈ a.compile.flatMap eliminate, satisfies x c) ↔ ∃ i, a.eval (Fin.cons i x)
    constructor
    · rintro ⟨c,hc,hs⟩
      obtain ⟨d,hd,hdc⟩ := List.mem_flatMap.mp hc
      obtain ⟨i,hi⟩ := (eliminate_spec d x).mp ⟨c,hdc,hs⟩
      exact ⟨i,(ha _).mp ⟨d,hd,hi⟩⟩
    · rintro ⟨i,hi⟩
      obtain ⟨d,hd,hs⟩ := (ha _).mpr hi
      obtain ⟨c,hc,he⟩ := (eliminate_spec d x).mpr ⟨i,hs⟩
      exact ⟨c,List.mem_flatMap.mpr ⟨d,hd,hc⟩,he⟩

def decideEval {n} (p : Formula n) (x : Fin n → ℕ) : Decidable (p.eval x) := by
  letI : Decidable (accepts x p.compile) := by unfold accepts satisfies; infer_instance
  exact decidable_of_iff (accepts x p.compile) (compile_spec p x)

end Formula
end FairInventories.IntegerLinear
