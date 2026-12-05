import FairInventories.Basic

namespace FairInventories

namespace FullSupport

def ScoreDominated {C : Type*} (x y : C → ℝ) : Prop :=
  ∃ f : Equiv.Perm C, ∀ i, x i ≤ y (f i)

theorem scoreDominated_refl {C : Type*} (x : C → ℝ) : ScoreDominated x x :=
  ⟨Equiv.refl C, fun _ => le_rfl⟩

theorem greedy_step_dominated {C : Type*} [DecidableEq C]
    (x y : C → ℝ) (p : ℝ) (i j : C) (hdom : ScoreDominated x y)
    (hi : ∀ a, x i ≤ x a) (hj : ∀ a, y j ≤ y a) :
    ScoreDominated (Function.update x i (x i + p)) (Function.update y j (y j + p)) := by
  obtain ⟨f, hf⟩ := hdom
  let g := f.trans (Equiv.swap (f i) j)
  refine ⟨g, ?_⟩
  intro a
  by_cases ha : a = i
  · subst a
    have hswap : g i = j := by simp [g]
    rw [hswap, Function.update_self, Function.update_self]
    have hpair : x i ≤ y j := by
      calc
        x i ≤ x (f.symm j) := hi _
        _ ≤ y (f (f.symm j)) := hf _
        _ = y j := by simp
    linarith
  · have hfa : f a ≠ f i := fun h => ha (f.injective h)
    rw [Function.update_of_ne ha]
    by_cases haf : f a = j
    · have hswap : g a = f i := by simp [g, haf]
      have hij : f i ≠ j := fun h => hfa (haf.trans h.symm)
      rw [hswap, Function.update_of_ne hij]
      have h := hf a
      rw [haf] at h
      exact h.trans (hj _)
    · have hswap : g a = f a := by
        simp [g, Equiv.swap_apply_of_ne_of_ne hfa haf]
      rw [hswap, Function.update_of_ne haf]
      exact hf a

inductive GreedyRun {C : Type*} [DecidableEq C] : (C → ℝ) → List ℝ → (C → ℝ) → Prop
  | nil (x : C → ℝ) : GreedyRun x [] x
  | step {x y : C → ℝ} {p : ℝ} {ps : List ℝ} (i : C)
      (hi : ∀ j, x i ≤ x j)
      (rest : GreedyRun (Function.update x i (x i + p)) ps y) : GreedyRun x (p :: ps) y

theorem GreedyRun.exists {C : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
    (x : C → ℝ) (ps : List ℝ) : ∃ y, GreedyRun x ps y := by
  induction ps generalizing x with
  | nil => exact ⟨x, GreedyRun.nil x⟩
  | cons p ps ih =>
    obtain ⟨i, hi⟩ := Finite.exists_min x
    obtain ⟨y, hy⟩ := ih (Function.update x i (x i + p))
    exact ⟨y, GreedyRun.step i hi hy⟩

theorem GreedyRun.dominated {C : Type*} [DecidableEq C]
    {x₀ x₁ y₀ y₁ : C → ℝ} {ps : List ℝ}
    (hx : GreedyRun x₀ ps x₁) (hy : GreedyRun y₀ ps y₁)
    (hdom : ScoreDominated x₀ y₀) : ScoreDominated x₁ y₁ := by
  induction hx generalizing y₀ y₁ with
  | nil x => cases hy; exact hdom
  | @step x x' p ps i hi hx ih =>
    cases hy with
    | step j hj hy =>
      exact ih hy (greedy_step_dominated x _ p i j hdom hi hj)

theorem GreedyRun.translate {C : Type*} [DecidableEq C]
    {x y : C → ℝ} {ps : List ℝ} (h : GreedyRun x ps y) (E : ℝ) :
    GreedyRun (fun i => x i + E) ps (fun i => y i + E) := by
  induction h with
  | nil x => exact GreedyRun.nil _
  | @step x y p ps i hi h ih =>
    have hupdate : Function.update (fun a => x a + E) i (x i + E + p) =
        fun a => Function.update x i (x i + p) a + E := by
      funext a
      by_cases ha : a = i
      · subst a; simp; ring
      · simp [ha]
    refine GreedyRun.step i (fun j => by linarith [hi j]) ?_
    simpa only [hupdate] using ih

theorem GreedyRun.perturbation_bounds {C : Type*} [DecidableEq C]
    {x₀ x₁ y₀ y₁ : C → ℝ} {ps : List ℝ} {E : ℝ}
    (hx : GreedyRun x₀ ps x₁) (hy : GreedyRun y₀ ps y₁)
    (hxy : ∀ i, x₀ i ≤ y₀ i ∧ y₀ i ≤ x₀ i + E) :
    ScoreDominated x₁ y₁ ∧ ScoreDominated y₁ (fun i => x₁ i + E) := by
  constructor
  · exact hx.dominated hy ⟨Equiv.refl C, fun i => (hxy i).1⟩
  · exact hy.dominated (hx.translate E) ⟨Equiv.refl C, fun i => (hxy i).2⟩

theorem dominated_range {C : Type*} {x y : C → ℝ} {w U E : ℝ}
    (hxy : ScoreDominated x y) (hyx : ScoreDominated y (fun i => x i + E))
    (hx : ∀ i, w ≤ x i ∧ x i ≤ U) : ∀ i, w ≤ y i ∧ y i ≤ U + E := by
  obtain ⟨f, hf⟩ := hxy
  obtain ⟨g, hg⟩ := hyx
  intro i
  constructor
  · have h := hf (f.symm i)
    simp only [Equiv.apply_symm_apply] at h
    exact (hx _).1.trans h
  · exact (hg i).trans (by linarith [(hx (g i)).2])

theorem dominated_minimum {C : Type*} {x y : C → ℝ} {w E : ℝ} (i : C)
    (hyx : ScoreDominated y (fun a => x a + E)) (hi : x i = w) :
    ∃ j, y j ≤ w + E := by
  obtain ⟨f, hf⟩ := hyx
  refine ⟨f.symm i, ?_⟩
  simpa only [Equiv.apply_symm_apply, hi] using hf (f.symm i)

theorem GreedyRun.sum {C : Type*} [Fintype C] [DecidableEq C]
    {x y : C → ℝ} {ps : List ℝ} (h : GreedyRun x ps y) :
    (∑ i, y i) = (∑ i, x i) + ps.sum := by
  induction h with
  | nil x => simp
  | @step x y p ps i hi h ih =>
    have hupdate : (∑ j, Function.update x i (x i + p) j) = (∑ j, x j) + p := by
      have hothers : (∑ j ∈ Finset.univ.erase i, Function.update x i (x i + p) j) =
          ∑ j ∈ Finset.univ.erase i, x j := by
        apply Finset.sum_congr rfl
        intro j hj
        exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      have hnew := Finset.sum_erase_add Finset.univ (Function.update x i (x i + p))
        (Finset.mem_univ i)
      have hold := Finset.sum_erase_add Finset.univ x (Finset.mem_univ i)
      rw [hothers, Function.update_self] at hnew
      linarith
    rw [ih, hupdate, List.sum_cons]
    ring

theorem GreedyRun.coordinate_bound {C : Type*} [DecidableEq C]
    {x y : C → ℝ} {ps : List ℝ} (h : GreedyRun x ps y) (i : C) (p : ℝ)
    (hitems : ∀ q ∈ ps, 0 ≤ q ∧ q ≤ p) (hbound : ∀ j, x i ≤ x j + p) :
    ∀ j, y i ≤ y j + p := by
  induction h with
  | nil x => exact hbound
  | @step x y q ps k hk h ih =>
    have hq := hitems q (by simp)
    have htail : ∀ q ∈ ps, 0 ≤ q ∧ q ≤ p := fun q hq => hitems q (by simp [hq])
    apply ih htail
    intro j
    by_cases hi : i = k <;> by_cases hj : j = k
    · subst i; subst j
      simp only [Function.update_self]
      linarith [hbound k]
    · subst i
      rw [Function.update_self, Function.update_of_ne hj]
      linarith [hk j]
    · subst j
      rw [Function.update_of_ne hi, Function.update_self]
      linarith [hbound k]
    · rw [Function.update_of_ne hi, Function.update_of_ne hj]
      exact hbound j

theorem GreedyRun.inserted_bound {C : Type*} [DecidableEq C]
    {x y : C → ℝ} {ps : List ℝ} {p : ℝ} (i : C)
    (hi : ∀ j, x i ≤ x j) (hp : 0 ≤ p)
    (h : GreedyRun (Function.update x i (x i + p)) ps y)
    (hitems : ∀ q ∈ ps, 0 ≤ q ∧ q ≤ p) : ∀ j, y i ≤ y j + p := by
  apply h.coordinate_bound i p hitems
  intro j
  by_cases hj : j = i
  · subst j; simp only [Function.update_self]; linarith
  · rw [Function.update_self, Function.update_of_ne hj]
    linarith [hi j]

theorem GreedyRun.spread_bound {C : Type*} [DecidableEq C]
    {x y : C → ℝ} {ps : List ℝ} (h : GreedyRun x ps y)
    (hitems : ∀ q ∈ ps, 0 ≤ q ∧ q ≤ 1) (hbound : ∀ i j, x i ≤ x j + 1) :
    ∀ i j, y i ≤ y j + 1 := fun i => h.coordinate_bound i 1 hitems (hbound i)

end FullSupport

end FairInventories
