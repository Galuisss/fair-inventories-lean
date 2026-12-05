import FairInventories.StableMain

namespace FairInventories
namespace StableEF

open InnerProductGeometry

variable {A G I : Type*} [Fintype A] [Fintype G] [Fintype I]

/-- Full rows in different valuation groups are not positive multiples. -/
def DirectionDistinct (w : I → G → ℝ) : Prop :=
  ∀ i j, i ≠ j → ¬ ∃ c : ℝ, 0 < c ∧ w j = c • w i

/-- Finitely many distinct nonzero directions have a positive angular separation. -/
theorem exists_angle_separation (w : I → G → ℝ) (hw : DirectionDistinct w) :
    ∃ δ : ℝ, 0 < δ ∧ AngleSeparated w δ := by
  classical
  let S : Finset (I × I) := Finset.univ.filter fun ij => ij.1 ≠ ij.2 ∧ w ij.1 ≠ 0 ∧ w ij.2 ≠ 0
  let θ : I × I → ℝ := fun ij => angle (WithLp.toLp 2 (w ij.1)) (WithLp.toLp 2 (w ij.2))
  have hθ : ∀ ij ∈ S, 0 < θ ij := by
    intro ij hij
    obtain ⟨hne, hi, hj⟩ := (Finset.mem_filter.mp hij).2
    apply lt_of_le_of_ne (angle_nonneg _ _) (Ne.symm _)
    intro hz
    obtain ⟨_, c, hc, he⟩ := angle_eq_zero_iff.mp hz
    apply hw ij.1 ij.2 hne
    refine ⟨c, hc, ?_⟩
    exact congrArg WithLp.ofLp he
  by_cases hS : S.Nonempty
  · obtain ⟨ij, hij, hmin⟩ := S.exists_min_image θ hS
    refine ⟨θ ij, hθ ij hij, fun i j hij hi hj => ?_⟩
    exact hmin (i, j) (by simp [S, hij, hi, hj])
  · refine ⟨1, by norm_num, fun i j hij hi hj => ?_⟩
    exact (hS ⟨(i, j), by simp [S, hij, hi, hj]⟩).elim

/-- Positive proportionality, including the single equivalence class of zero rows. -/
def rowSetoid (v : A → G → ℝ) : Setoid A where
  r a b := ∃ c : ℝ, 0 < c ∧ ∀ z, v a z = c * v b z
  iseqv := by
    constructor
    · intro a
      exact ⟨1, by norm_num, by simp⟩
    · rintro a b ⟨c, hc, he⟩
      refine ⟨c⁻¹, inv_pos.mpr hc, fun z => ?_⟩
      rw [he z]
      field_simp
    · rintro a b c ⟨r, hr, her⟩ ⟨s, hs, hes⟩
      refine ⟨r * s, mul_pos hr hs, fun z => ?_⟩
      rw [her z, hes z]
      ring

abbrev ValuationGroup (v : A → G → ℝ) := Quotient (rowSetoid v)

noncomputable instance valuationGroupFintype (v : A → G → ℝ) : Fintype (ValuationGroup v) :=
  Fintype.ofFinite _

def valuationGroupOf (v : A → G → ℝ) (a : A) : ValuationGroup v := Quotient.mk (rowSetoid v) a

noncomputable def valuationGroupRow (v : A → G → ℝ) (i : ValuationGroup v) : G → ℝ :=
  v (Quotient.out i)

theorem valuationGroupOf_surjective (v : A → G → ℝ) : Function.Surjective (valuationGroupOf v) :=
  Quotient.mk_surjective

theorem valuationGroup_represents (v : A → G → ℝ) :
    Represents v (valuationGroupOf v) (valuationGroupRow v) := by
  intro a
  exact (rowSetoid v).symm (Quotient.mk_out (s := rowSetoid v) a)

theorem valuationGroup_distinct (v : A → G → ℝ) : DirectionDistinct (valuationGroupRow v) := by
  intro i j hij
  rintro ⟨c, hc, he⟩
  apply hij
  have hr : (rowSetoid v).r (Quotient.out j) (Quotient.out i) :=
    ⟨c, hc, fun z => congrFun he z⟩
  have heq := Quotient.sound hr
  simpa only [Quotient.out_eq] using heq.symm

/-- Theorem 1.3 for the actual full valuation groups of any real additive profile. -/
theorem stable_inventory_lattice (v : A → G → ℝ) [Nonempty A] :
    ∃ M : ℕ, ∀ k : G → ℕ, (∀ z, M ≤ k z) →
      (FeasibleEF v k ↔ (fun z => (k z : ℤ)) ∈
        inventoryLattice (valuationGroupOf v) (valuationGroupRow v)) := by
  obtain ⟨δ, hδ, hsep⟩ := exists_angle_separation _ (valuationGroup_distinct v)
  exact exists_stable_threshold _ _ (valuationGroup_represents v) (valuationGroupOf_surjective v) δ hδ hsep

/-- The SODA characterization stated directly for a profile. -/
theorem eventually_all_EF_iff (v : A → G → ℝ) [Nonempty A] :
    Sufficient (FeasibleEF v) Set.univ ↔
      inventoryLattice (valuationGroupOf v) (valuationGroupRow v) = ⊤ := by
  obtain ⟨δ, hδ, hsep⟩ := exists_angle_separation _ (valuationGroup_distinct v)
  exact sufficient_all_iff_lattice_top _ _ (valuationGroup_represents v)
    (valuationGroupOf_surjective v) δ hδ hsep

/-- Equal division proves the zero-threshold special case with one valuation group. -/
theorem feasible_equal_division (v : A → G → ℝ) (k : G → ℕ)
    (hk : ∀ z, Fintype.card A ∣ k z) : FeasibleEF v k := by
  refine ⟨fun _ z => k z / Fintype.card A, ?_, fun _ _ => le_rfl⟩
  intro z
  simpa using Nat.mul_div_cancel' (hk z)

end StableEF
end FairInventories
