import FairInventories.SliceSeparation
import FairInventories.PriceGroup
import FairInventories.ZeroColumns

namespace FairInventories

open RichCriterion

variable {A G : Type*} [Fintype A] [Fintype G] [Nonempty A]

/-- Localization on a slice whose growing columns have full support, for the
unscaled original real matrix. -/
theorem physical_unit_of_full_growth (v : A → G → ℝ) (hv : ∀ a z, 0 ≤ v a z)
    (live : ∀ z, ∃ a, 0 < v a z) (k : ℕ → G → ℕ) (J : Set G) (hJ : J.Nonempty)
    (hs : OnSlice k J) (hfail : ∀ n, ¬ FeasibleEFX v (k n)) (full : ∀ a z, z ∈ J → 0 < v a z) :
    ∃ g ∈ J, PhysicalUnit v J g := by
  classical
  obtain ⟨z₀,hz₀⟩ := hJ
  let : Nonempty G := ⟨z₀⟩
  let H := J.toFinite.toFinset
  have hH : (H : Set G) = J := by simp [H]
  have hn (a : A) : ¬ Ignores (v a) H := by
    intro h; exact (full a z₀ hz₀).ne' (h _ (hH ▸ hz₀))
  let v' := normalized H v
  let f := classOf H v
  have hscale (a : A) : 0 < scale H (v a) := inv_pos.mpr (Real.sqrt_pos.mpr (norm_sq_pos (hn a)))
  have hv' (a z) : 0 ≤ v' a z := mul_nonneg (hscale a).le (hv a z)
  have hf' (a z) (hz : z ∈ J) : 0 < v' a z := mul_pos (hscale a) (full a z hz)
  have hfail' (n) : ¬ FeasibleEFX v' (k n) := fun he => hfail n
    ((feasibleEFX_rescale v (fun a => scale H (v a)) hscale _).mp he)
  have gr : ProjectedGroups v' J f (fun j => j.val) := hH ▸ normalized_groups v hv H hn
  by_cases hsplit : ∃ a b, f a ≠ f b
  · obtain ⟨a,b,hab⟩ := hsplit
    obtain ⟨n,h⟩ := hs.cannot_fail (gr.separated_full_slice hv' ⟨z₀,hz₀⟩ hf' (k 0) a b hab)
    exact (hfail' n h).elim
  · push Not at hsplit
    have winner (z : G) : ∃ i, ∀ a, v' a z ≤ v' i z := by
      obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun a => v' a z) Finset.univ_nonempty
      exact ⟨i,fun a => hi a (Finset.mem_univ _)⟩
    choose b hb using winner
    let p (z : G) := v' (b z) z
    have hp (z : G) : 0 < p z := by
      obtain ⟨i,hi⟩ := live z
      exact (mul_pos (hscale i) hi).trans_le (hb _ _)
    have heq (i z) (hz : z ∈ J) : v' i z = p z := by
      rw [gr.agree i z hz]
      exact (congrArg (fun q => q.val z) (hsplit i (b z))).trans (gr.agree (b z) z hz).symm
    obtain ⟨g,hg,hsupp,hm⟩ := physical_unit_of_common_prices v' J ⟨z₀,hz₀⟩ k hs hfail' hv'
      p hp heq (fun i z => hb z i) (fun z => ⟨b z,rfl⟩)
    refine ⟨g,hg,fun a => full _ _ hg,?_⟩
    intro z hz; obtain ⟨m,hmp,he⟩ := hm z hz
    refine ⟨m,hmp,?_⟩
    intro a
    apply mul_left_cancel₀ (hscale a).ne'
    simpa only [v',normalized,mul_left_comm] using he a

/-- A mixed column is positive for at least one agent and zero for another. -/
def MixedColumn (v : A → G → ℝ) (c : G) : Prop := (∃ a, 0 < v a c) ∧ ∃ a, v a c = 0

theorem localization_of_mixed_sufficiency (v : A → G → ℝ) (hv : ∀ a z, 0 ≤ v a z)
    (live : ∀ z, ∃ a, 0 < v a z)
    (mixed : ∀ z, MixedColumn v z → Sufficient (FeasibleEFX v) {z})
    (k : ℕ → G → ℕ) (J : Set G) (hne : J.Nonempty) (hs : OnSlice k J)
    (hfail : ∀ n, ¬ FeasibleEFX v (k n)) : ∃ g ∈ J, PhysicalUnit v J g := by
  apply physical_unit_of_full_growth v hv live k J hne hs hfail
  intro a z hz
  by_contra! h
  obtain ⟨M,hM⟩ := mixed z ⟨live z,a,le_antisymm h (hv a z)⟩
  obtain ⟨N,hN⟩ := hs.1 z hz M
  exact hfail N (hM _ (by simpa only [Set.mem_singleton_iff, forall_eq] using hN N le_rfl))

theorem physicalUnit_integral {v : A → G → ℝ} {J : Set G} {g : G} (h : PhysicalUnit v J g) :
    IntegralOn v J := by
  classical
  choose m hm using fun (z : J) => h.2 z z.property
  let d (z : G) : ℤ := if hz : z ∈ J then m ⟨z,hz⟩ else 0
  refine ⟨fun a => (v a g)⁻¹,fun _ => d,fun a => inv_pos.mpr (h.1 a),?_⟩
  intro a z hz
  rw [(hm ⟨z,hz⟩).2 a]
  simp [d,hz,mul_comm,mul_left_comm,(h.1 a).ne']

/-- The semilinearity implication of Theorem 4.3 for the reduced (live) types. -/
theorem semilinear_of_mixed_sufficiency (v : A → G → ℝ) (hv : ∀ a z, 0 ≤ v a z)
    (live : ∀ z, ∃ a, 0 < v a z)
    (mixed : ∀ z, MixedColumn v z → Sufficient (FeasibleEFX v) {z}) :
    IsSemilinearSet {k | FeasibleEFX v k} ∧ IsSemilinearSet {k | ¬ FeasibleEFX v k} := by
  classical
  obtain ⟨L,hL⟩ := bounded_outside_of_slice (FeasibleEFX v) (IntegralOn v) (by
    intro k J hs hf
    by_cases hj : J.Nonempty
    · obtain ⟨g,_,hg⟩ := localization_of_mixed_sufficiency v hv live mixed k J hj hs hf
      exact physicalUnit_integral hg
    · exact ⟨fun _ => 1,fun _ _ => 0,fun _ => one_pos,fun i z hz => (hj ⟨z,hz⟩).elim⟩)
  exact feasibleEFX_semilinear_of_localization v L hL

end FairInventories
