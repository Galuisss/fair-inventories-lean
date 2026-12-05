import FairInventories.EffectiveSliceCode

namespace FairInventories.CoverCode

open IntegerLinear

variable {t : ℕ}

/-- The coordinates outside J are fixed to F. -/
def guard (J : Finset (Fin t)) (F : Fin t → ℕ) : Formula t :=
  Formula.all (List.ofFn fun z => if z ∈ J then Formula.yes else Formula.eqT (.var z) (.const (F z)))

theorem guard_spec (J : Finset (Fin t)) (F k : Fin t → ℕ) :
    (guard J F).eval k ↔ ∀ z ∉ J, k z = F z := by
  simp only [guard,Formula.eval_all,List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff]
  constructor
  · intro h z hz; simpa [hz] using h z
  · intro h z; by_cases hz : z ∈ J <;> simp [hz,h]

def deep (J : Finset (Fin t)) (M : ℕ) : Formula t :=
  Formula.all (List.ofFn fun z => if z ∈ J then .atom (.ge ((Term.var z).plus (.const (- (M : ℤ))))) else Formula.yes)

theorem deep_spec (J : Finset (Fin t)) (M : ℕ) (k : Fin t → ℕ) :
    (deep J M).eval k ↔ ∀ z ∈ J, M ≤ k z := by
  simp only [deep,Formula.eval_all,List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff]
  constructor
  · intro h z hz; have hh := h z; simp [hz,Formula.eval,Atom.Holds] at hh; omega
  · intro h z; by_cases hz : z ∈ J
    · simp [hz,Formula.eval,Atom.Holds]; have := h z hz; omega
    · simp [hz]

/-- A slice is described by integer arithmetic, or all its sufficiently deep
points are feasible. In the latter case recurse after fixing a small coordinate. -/
abbrev Rule (t : ℕ) := Finset (Fin t) → (Fin t → ℕ) → Sum (Formula t) ℕ

def ruleSpec (P : (Fin t → ℕ) → Prop) (rule : Rule t) := ∀ J F,
  match rule J F with
  | .inl f => ∀ k, f.eval k ↔ (∀ z ∉ J, k z = F z) ∧ P k
  | .inr M => ∀ k, (∀ z ∉ J, k z = F z) → (∀ z ∈ J, M ≤ k z) → P k

def compile (rule : Rule t) : ℕ → Finset (Fin t) → (Fin t → ℕ) → Formula t
  | 0, J, F => match rule J F with
    | .inl f => f
    | .inr _ => guard J F
  | b+1, J, F => match rule J F with
    | .inl f => f
    | .inr M => .and (guard J F) (.or (deep J M)
      (Formula.any ((List.finRange t).flatMap fun z => if z ∈ J then
        (List.range M).map fun k => compile rule b (J.erase z) (Function.update F z k) else [])))

theorem compile_spec (P : (Fin t → ℕ) → Prop) (rule : Rule t) (h : ruleSpec P rule)
    (b : ℕ) (J : Finset (Fin t)) (F k : Fin t → ℕ) (hb : J.card ≤ b) :
    (compile rule b J F).eval k ↔ (∀ z ∉ J, k z = F z) ∧ P k := by
  induction b generalizing J F with
  | zero =>
    have hj : J = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hb); subst J
    have hh := h ∅ F
    cases hr : rule ∅ F with
    | inl f => rw [hr] at hh; simpa only [compile,hr] using hh k
    | inr M =>
      rw [hr] at hh
      simp only [compile,hr,guard_spec]
      exact ⟨fun hg => ⟨hg,hh k hg (by simp)⟩,And.left⟩
  | succ b ih =>
    have hh := h J F
    cases hr : rule J F with
    | inl f => rw [hr] at hh; simpa only [compile,hr] using hh k
    | inr M =>
      rw [hr] at hh
      simp only [compile,hr,Formula.eval,guard_spec,deep_spec,Formula.eval_any,List.mem_flatMap,List.mem_finRange,
        true_and]
      constructor
      · rintro ⟨hg,hd | ⟨p,⟨z,hz⟩,hp⟩⟩
        · exact ⟨hg,hh k hg hd⟩
        · by_cases hJ : z ∈ J
          · simp only [ite_eq_left hJ,List.mem_map,List.mem_range] at hz
            obtain ⟨j,hj,rfl⟩ := hz
            exact ⟨hg,((ih _ _ (by have := Finset.card_erase_lt_of_mem hJ; omega)).mp hp).2⟩
          · simp [hJ] at hz
      · rintro ⟨hg,hp⟩
        refine ⟨hg,?_⟩
        by_cases hd : ∀ z ∈ J, M ≤ k z
        · exact Or.inl hd
        · push Not at hd
          obtain ⟨z,hz,hsmall⟩ := hd
          right
          let F' := Function.update F z (k z)
          refine ⟨compile rule b (J.erase z) F',⟨z,?_⟩,
            (ih _ _ (by have := Finset.card_erase_lt_of_mem hz; omega)).mpr ⟨?_,hp⟩⟩
          · simp only [ite_eq_left hz,List.mem_map,List.mem_range]; exact ⟨k z,hsmall,rfl⟩
          · intro j hj
            by_cases h' : j = z
            · subst j; simp [F']
            · simpa [F',h'] using hg j (by simpa [h'] using hj)

def description (rule : Rule t) : Formula t := compile rule t Finset.univ 0

theorem description_spec (P : (Fin t → ℕ) → Prop) (rule : Rule t) (h : ruleSpec P rule) (k) :
    (description rule).eval k ↔ P k := by
  simpa [description] using compile_spec P rule h t Finset.univ 0 k (by simp)

end FairInventories.CoverCode
