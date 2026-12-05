import FairInventories.EffectiveDenseCosets

namespace FairInventories
namespace EffectiveBasis

open scoped BigOperators Topology
open Set

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Anchored solutions of a complete system of difference constraints. -/
def PotentialSet (c : A → A → ℝ) (a₀ : A) : Set (A → ℝ) :=
  {p | p a₀ = 0 ∧ ∀ a b, p b - p a ≤ c a b}

theorem potentialSet_compact (c : A → A → ℝ) (a₀ : A) : IsCompact (PotentialSet c a₀) := by
  have hc : IsClosed (PotentialSet c a₀) := by
    have h₀ : IsClosed {p : A → ℝ | p a₀ = 0} := isClosed_eq (continuous_apply _) continuous_const
    have h₁ : IsClosed {p : A → ℝ | ∀ a b, p b - p a ≤ c a b} := by
      simp only [setOf_forall]
      exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_le (by fun_prop) continuous_const
    exact h₀.inter h₁
  apply (isCompact_Icc : IsCompact (Icc (fun a => -c a a₀) (fun a => c a₀ a))).of_isClosed_subset hc
  intro p hp
  exact ⟨fun a => by have := hp.2 a a₀; rw [hp.1] at this; linarith,
    fun a => by have := hp.2 a₀ a; simpa only [hp.1, sub_zero] using this⟩

theorem potential_perturbation (c : A → A → ℝ) (a₀ : A) {p : A → ℝ}
    (hp : p ∈ PotentialSet c a₀) (d : A → ℝ) (hd₀ : d a₀ = 0)
    (hd : ∀ a b, p b - p a = c a b → d b = d a) :
    ∃ ε : ℝ, 0 < ε ∧ (p + ε • d) ∈ PotentialSet c a₀ ∧ (p - ε • d) ∈ PotentialSet c a₀ := by
  have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ a b, (p b + t * d b) - (p a + t * d a) ≤ c a b := by
    rw [Filter.eventually_all]
    intro a
    rw [Filter.eventually_all]
    intro b
    by_cases hab : d b = d a
    · exact Filter.Eventually.of_forall fun t => by simpa [hab] using hp.2 a b
    · have hstrict : p b - p a < c a b := lt_of_le_of_ne (hp.2 a b) (fun h => hab (hd a b h))
      have hh : ContinuousAt (fun t : ℝ => (p b + t * d b) - (p a + t * d a)) 0 := by fun_prop
      exact (hh.eventually (isOpen_Iio.mem_nhds (by simpa using hstrict))).mono fun _ h => h.le
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hev
  have hpos := he (y := ε / 2) (by simp [abs_of_pos hε]; linarith)
  have hneg := he (y := -(ε / 2)) (by simp [abs_of_pos hε]; linarith)
  refine ⟨ε / 2, by positivity, ⟨?_, hpos⟩, ⟨?_, ?_⟩⟩
  · simp [hp.1, hd₀]
  · simp [hp.1, hd₀]
  · intro a b
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_add_neg, neg_mul] using hneg a b

/-- At a vertex, the graph of tight comparisons connects every agent to the anchor. -/
theorem extreme_tight_connected (c : A → A → ℝ) (a₀ : A) {p : A → ℝ}
    (hp : p ∈ (PotentialSet c a₀).extremePoints ℝ) :
    ∀ a, (SimpleGraph.fromRel (fun a b => p b - p a = c a b)).Reachable a a₀ := by
  classical
  intro a
  let graph := SimpleGraph.fromRel (fun a b => p b - p a = c a b)
  by_contra hn
  let d : A → ℝ := fun b => if graph.Reachable a b then 1 else 0
  have hd₀ : d a₀ = 0 := by simp [d, graph, hn]
  have hda : d a = 1 := by simp [d, SimpleGraph.Reachable.refl]
  have hd : ∀ b e, p e - p b = c b e → d e = d b := by
    intro b e hbe
    by_cases hbeq : b = e
    · simp [hbeq]
    · have hadj : graph.Adj b e := (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hbeq, Or.inl hbe⟩
      have hr : graph.Reachable a e ↔ graph.Reachable a b :=
        ⟨fun h => h.trans hadj.reachable.symm, fun h => h.trans hadj.reachable⟩
      simp only [d, propext hr]
  obtain ⟨ε, hε, hplus, hminus⟩ := potential_perturbation c a₀ hp.1 d hd₀ hd
  have hmid : p ∈ openSegment ℝ (p + ε • d) (p - ε • d) := by
    rw [mem_openSegment_iff_div]
    refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
    ext b
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have heq := hp.2 hplus hminus hmid
  have hh := congrFun heq a
  simp only [Pi.add_apply, Pi.smul_apply, hda, smul_eq_mul, mul_one] at hh
  linarith

variable {K : Type*} [AddCommGroup K]

/-- Directed edge weights along an undirected path. -/
def walkCost {graph : SimpleGraph A} (w : A → A → K) : {a b : A} → graph.Walk a b → K
  | _, _, .nil => 0
  | a, _, .cons (v := b) _ tail => w a b + walkCost w tail

theorem walkCost_potential {graph : SimpleGraph A} (w : A → A → ℝ) (p : A → ℝ)
    (hw : ∀ a b, graph.Adj a b → w a b = p b - p a) {a b : A} (path : graph.Walk a b) :
    walkCost w path = p b - p a := by
  induction path with
  | nil => simp [walkCost]
  | @cons a b e hab tail ih => rw [walkCost, hw a b hab, ih]; ring

theorem walkCost_mapLe {graph graph' : SimpleGraph A} (h : graph ≤ graph') (w : A → A → K)
    {a b : A} (path : graph.Walk a b) : walkCost w (path.mapLe h) = walkCost w path := by
  induction path with
  | nil => rfl
  | @cons a b e hab tail ih =>
    change w a b + walkCost w (tail.mapLe h) = w a b + walkCost w tail
    rw [ih]

/-- Finite codes for every possible vertex of the anchored difference polytope. -/
abbrev PotentialCode (A : Type*) [DecidableEq A] (a₀ : A) :=
  (A → A → Bool) × ((a : A) → (⊤ : SimpleGraph A).Path a a₀)

def edgeChoice (c : A → A → K) (bits : A → A → Bool) (a b : A) : K :=
  if bits a b then c a b else -c b a

def codedPotential (c : A → A → K) (a₀ : A) (code : PotentialCode A a₀) : A → K :=
  fun a => -walkCost (edgeChoice c code.1) (code.2 a).val

/-- Every vertex is one of the finitely many coded potentials. -/
theorem extreme_is_coded (c : A → A → ℝ) (a₀ : A) {p : A → ℝ}
    (hp : p ∈ (PotentialSet c a₀).extremePoints ℝ) :
    ∃ code : PotentialCode A a₀, codedPotential c a₀ code = p := by
  classical
  let graph := SimpleGraph.fromRel (fun a b => p b - p a = c a b)
  let bits : A → A → Bool := fun a b => decide (p b - p a = c a b)
  have hw : ∀ a b, graph.Adj a b → edgeChoice c bits a b = p b - p a := by
    intro a b hab
    obtain ⟨_, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).mp hab
    · simp [edgeChoice, bits, h]
    · by_cases hf : p b - p a = c a b
      · simp [edgeChoice, bits, hf]
      · simp [edgeChoice, bits, hf]
        linarith
  have hpath : ∀ a, ∃ path : graph.Walk a a₀, path.IsPath := fun a => (extreme_tight_connected c a₀ hp a).exists_isPath
  choose path hpath using hpath
  let paths : (a : A) → (⊤ : SimpleGraph A).Path a a₀ := fun a =>
    ⟨(path a).mapLe le_top, (hpath a).mapLe le_top⟩
  refine ⟨⟨bits, paths⟩, funext fun a => ?_⟩
  change -walkCost (edgeChoice c bits) ((path a).mapLe le_top) = p a
  rw [walkCost_mapLe, walkCost_potential _ p hw, hp.1.1]
  ring

/-- A coded vertex attains the maximum of any continuous linear objective. -/
theorem exists_coded_maximizer (c : A → A → ℝ) (a₀ : A) (l : (A → ℝ) →L[ℝ] ℝ)
    {p : A → ℝ} (hp : p ∈ PotentialSet c a₀) :
    ∃ code : PotentialCode A a₀, codedPotential c a₀ code ∈ PotentialSet c a₀ ∧
      l p ≤ l (codedPotential c a₀ code) := by
  have hP := potentialSet_compact c a₀
  have hface : IsExposed ℝ (PotentialSet c a₀) (l.toExposed (PotentialSet c a₀)) :=
    ContinuousLinearMap.toExposed.isExposed
  obtain ⟨q, hq, hmax⟩ := hP.exists_isMaxOn ⟨p, hp⟩ l.continuous.continuousOn
  obtain ⟨r, hr⟩ := (hface.isCompact hP).extremePoints_nonempty ⟨q, hq, hmax⟩
  have hext := hface.isExtreme.extremePoints_subset_extremePoints hr
  obtain ⟨code, hcode⟩ := extreme_is_coded c a₀ hext
  exact ⟨code, hcode ▸ hext.1, hcode ▸ hr.1.2 p hp⟩

end EffectiveBasis
end FairInventories
