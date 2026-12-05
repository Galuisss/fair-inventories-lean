import FairInventories.StableDivisible

namespace FairInventories

namespace FiveAgents

open Polynomial

private theorem util_powers_injective {G : Type*} [Fintype G] (e : G → ℕ)
    (he : Function.Injective e) (θ : ℝ) (hθ : Transcendental ℤ θ) :
    Function.Injective (util (fun z => θ ^ e z)) := by
  classical
  let P (x : G → ℕ) : Polynomial ℤ := ∑ z, monomial (e z) (x z : ℤ)
  have ev (x) : aeval θ (P x) = util (fun z => θ ^ e z) x := by
    simp [P,util,aeval_monomial,mul_comm]
  have co (x) (z : G) : (P x).coeff (e z) = (x z : ℤ) := by
    simp [P,finsetSum_coeff,coeff_monomial, he.eq_iff]
  intro x y hxy
  have hP : P x = P y := transcendental_iff_injective.mp hθ ((ev x).trans (hxy.trans (ev y).symm))
  funext z
  exact_mod_cast (co x z).symm.trans ((congrArg (fun p : Polynomial ℤ => p.coeff (e z)) hP).trans (co y z))

def profile {G : Type*} (u w : G → ℝ) (a : Fin 5) := if a.val < 2 then u else w

/-- An EF allocation assigns identical bundles within each group of the five-agent example. -/
theorem rigid {G : Type*} [Fintype G] (u w : G → ℝ)
    (hu : Function.Injective (util u)) (hw : Function.Injective (util w))
    {x : Fin 5 → G → ℕ} (he : EF (profile u w) x) :
    x 0 = x 1 ∧ x 2 = x 3 ∧ x 2 = x 4 := by
  refine ⟨hu (le_antisymm ?_ ?_), hw (le_antisymm ?_ ?_), hw (le_antisymm ?_ ?_)⟩
  · simpa [profile] using he 1 0
  · simpa [profile] using he 0 1
  · simpa [profile] using he 3 2
  · simpa [profile] using he 2 3
  · simpa [profile] using he 4 2
  · simpa [profile] using he 2 4

theorem necessary_all {G : Type*} [Fintype G] (u w : G → ℝ)
    (hu : Function.Injective (util u)) (hw : Function.Injective (util w))
    (H : Set G) (hs : Sufficient (FeasibleEF (profile u w)) H) : H = Set.univ := by
  classical
  apply Set.eq_univ_of_forall
  intro z; by_contra hz
  obtain ⟨M,hM⟩ := hs
  let k (j : G) := if j = z then 1 else M
  obtain ⟨x,hc,he⟩ := hM k (by intro j hj; simp [k, show j ≠ z by rintro rfl; exact hz hj])
  obtain ⟨ha,hb,hd⟩ := rigid u w hu hw he
  have h := hc z
  rw [Fin.sum_univ_five, ← ha, ← hb, ← hd] at h
  simp [k] at h
  omega

theorem exists_positive_rigid_rows (t : ℕ) (ht : 2 ≤ t) :
    ∃ u w : Fin t → ℝ, (∀ z, 0 < u z ∧ 0 < w z) ∧ Function.Injective (util u) ∧
      Function.Injective (util w) ∧ ¬ ∃ s : ℝ, ∀ z, w z = s * u z := by
  obtain ⟨θ,hθ,hθ1,_⟩ := dense_liouville.exists_between (by norm_num : (1:ℝ) < 2)
  let u (i : Fin t) := θ ^ i.val
  let w (i : Fin t) := θ ^ (2 * i.val)
  refine ⟨u,w, fun z => ⟨pow_pos (by linarith) _, pow_pos (by linarith) _⟩,
    util_powers_injective _ Fin.val_injective θ hθ.transcendental,
    util_powers_injective _ (fun x y h => Fin.ext (by change 2*x.val = 2*y.val at h; omega)) θ hθ.transcendental, ?_⟩
  rintro ⟨s,hs⟩
  have h0 := hs ⟨0,by omega⟩
  have h1 := hs ⟨1,by omega⟩
  simp [u,w] at h0 h1
  nlinarith

/-- For every number of types at least two, five strictly positive agents can
require precisely the full set of types to be abundant. -/
theorem example_all_types (t : ℕ) (ht : 2 ≤ t) :
    ∃ v : Fin 5 → Fin t → ℝ, (∀ a z, 0 < v a z) ∧
      ∀ H, Sufficient (FeasibleEF v) H ↔ H = Set.univ := by
  classical
  obtain ⟨u,w,hpos,hu,hw,hdir⟩ := exists_positive_rigid_rows t ht
  let v := profile u w
  let f (a : Fin 5) := decide (2 ≤ a.val)
  let row (b : Bool) := if b then w else u
  let E := EuclideanSpace ℝ (Fin t)
  let U : E := WithLp.toLp 2 u
  let W : E := WithLp.toLp 2 w
  let δ := InnerProductGeometry.angle U W
  have hd : 0 < δ := by
    apply lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _)
    intro h
    obtain ⟨_,s,_,hs⟩ := InnerProductGeometry.angle_eq_zero_iff.mp h.symm
    exact hdir ⟨s,fun z => congrArg (fun x : E => x z) hs⟩
  have sep : StableEF.AngleSeparated row δ := by
    intro i j hij _ _
    cases i <;> cases j <;> simp_all [row,δ,U,W,InnerProductGeometry.angle_comm]
  have rep : StableEF.Represents v f row := by
    intro a
    refine ⟨1,by norm_num, ?_⟩
    intro z
    by_cases h : a.val < 2 <;> simp [v,profile,row,f,h, Nat.not_le_of_gt, Nat.le_of_not_gt]
  have g2 : StableEF.groupSize f false = 2 := by
    simp only [StableEF.groupSize,Finset.card_filter,Fin.sum_univ_five]; norm_num [f]
  have g3 : StableEF.groupSize f true = 3 := by
    simp only [StableEF.groupSize,Finset.card_filter,Fin.sum_univ_five]; norm_num [f]
  have hg : StableEF.groupGcd f = 1 := by
    have h := Nat.dvd_gcd (g2 ▸ StableEF.groupGcd_dvd f false) (g3 ▸ StableEF.groupGcd_dvd f true)
    exact Nat.dvd_one.mp h
  refine ⟨v,?_,fun H => ⟨necessary_all u w hu hw H,?_⟩⟩
  · intro a z; by_cases h : a.val < 2 <;> simp [v,profile,h,hpos]
  · rintro rfl
    let R := 4 * ((Fintype.card (Fin 5) : ℝ) ^ 2 / StableEF.groupGcd f) *
        (1 + 1 / Real.sin (min δ (Real.pi / 2)))
    refine ⟨⌈R⌉₊, ?_⟩
    intro k hk
    obtain ⟨x,hx,he,_⟩ := StableEF.feasible_divisible f row rep δ hd sep k (by simp [hg])
      (fun z => (Nat.le_ceil R).trans (by exact_mod_cast hk z (Set.mem_univ _)))
    exact ⟨x,hx,he⟩

end FiveAgents
end FairInventories
