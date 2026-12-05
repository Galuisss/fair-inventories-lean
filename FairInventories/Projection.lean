import FairInventories.RichPositive
import FairInventories.StableMain
import FairInventories.StableGroups

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G]

def restrictRow (H : Finset G) (b : G → ℝ) (z : H) := b z

def extendStock [DecidableEq G] (H : Finset G) (b : H → ℕ) (z : G) :=
  if h : z ∈ H then b ⟨z,h⟩ else 0

theorem util_extend [DecidableEq G] (H : Finset G) (v : G → ℝ) (b : H → ℕ) :
    util v (extendStock H b) = util (restrictRow H v) b := by
  classical
  unfold util
  rw [← Finset.sum_subset (Finset.subset_univ H) (fun z _ hz => by simp [extendStock,hz])]
  rw [Finset.sum_subtype H (p := fun z => z ∈ H) (fun _ => Iff.rfl)]
  apply Finset.sum_congr rfl; intro z _; simp [extendStock,restrictRow,z.property]

theorem feasibleEF_extend [DecidableEq G] (v : A → G → ℝ) (H : Finset G) (k : H → ℕ) :
    FeasibleEF v (extendStock H k) ↔ FeasibleEF (fun a => restrictRow H (v a)) k := by
  classical
  constructor
  · rintro ⟨x,hc,he⟩
    let y (i : A) (z : H) := x i z
    have heq (a : A) : extendStock H (y a) = x a := by
      funext z
      by_cases hz : z ∈ H
      · simp [extendStock,y,hz]
      · have hi := (Finset.single_le_sum (f := fun i => x i z) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ a)).trans (hc z).le
        simp [extendStock,hz] at hi ⊢
        exact hi.symm
    refine ⟨y, ?_, ?_⟩
    · intro z; simpa [y,extendStock,z.property] using hc z.val
    · intro i j
      simpa only [← util_extend, heq] using he i j
  · rintro ⟨x,hc,he⟩
    refine ⟨fun i => extendStock H (x i), ?_, ?_⟩
    · intro z; by_cases hz : z ∈ H
      · simpa [extendStock,hz] using hc ⟨z,hz⟩
      · simp [extendStock,hz]
    · intro i j; simpa only [util_extend] using he i j

theorem pureEF_iff_restrict (v : A → G → ℝ) (H : Finset G) :
    (∃ M : ℕ, ∀ k, (∀ z ∈ H, M ≤ k z) → (∀ z ∉ H, k z = 0) → FeasibleEF v k) ↔
      Sufficient (FeasibleEF (fun a => restrictRow H (v a))) Set.univ := by
  classical
  constructor
  · rintro ⟨M,h⟩
    refine ⟨M,fun k hk => (feasibleEF_extend v H k).mp (h _ ?_ ?_)⟩
    · intro z hz; simpa [extendStock,hz] using hk ⟨z,hz⟩ (Set.mem_univ _)
    · intro z hz; simp [extendStock,hz]
  · rintro ⟨M,h⟩
    refine ⟨M,?_⟩
    intro k hk ho
    let b (z : H) := k z
    have he : extendStock H b = k := by
      ext z; by_cases hz : z ∈ H <;> simp [extendStock,b,hz,ho]
    rw [← he]
    exact (feasibleEF_extend v H b).mpr (h b (fun z _ => hk z z.property))

variable {I : Type*} [Fintype I]

theorem ProjectedGroups.sufficient_iff_lattice_and_prices [Nonempty A] {v : A → G → ℝ}
    {H : Finset G} {f : A → I} {w : I → G → ℝ} (g : ProjectedGroups v H f w)
    (hf : Function.Surjective f) (δ : ℝ) (hδ : 0 < δ)
    (hsep : StableEF.AngleSeparated (fun i => restrictRow H (w i)) δ) :
    Sufficient (FeasibleEF v) H ↔
      StableEF.inventoryLattice f (fun i => restrictRow H (w i)) = ⊤ ∧
        ∀ z ∉ H, Passes v f w z := by
  rw [g.sufficient_iff_pure_and_prices]
  apply and_congr_left'
  refine (pureEF_iff_restrict v H).trans ?_
  exact StableEF.sufficient_all_iff_lattice_top f _ (fun a =>
    ⟨1,one_pos,fun z => by simpa [restrictRow] using g.agree a z z.property⟩) hf δ hδ hsep

theorem feasibleEF_rescale (v : A → G → ℝ) (c : A → ℝ) (hc : ∀ i, 0 < c i) (k : G → ℕ) :
    FeasibleEF (fun i z => c i * v i z) k ↔ FeasibleEF v k := by
  have he (x : A → G → ℕ) : EF (fun i z => c i * v i z) x ↔ EF v x := by
    simp only [EF,util,mul_assoc,← Finset.mul_sum,mul_le_mul_iff_right₀ (hc _)]
  simp only [FeasibleEF,he]

namespace RichCriterion

noncomputable section
open Classical in
def mask (H : Finset G) (v : G → ℝ) (z : G) : ℝ := if z ∈ H then v z else 0

def scale (H : Finset G) (v : G → ℝ) : ℝ := (Real.sqrt (mask H v ⬝ᵥ mask H v))⁻¹

def direction (H : Finset G) (v : G → ℝ) : G → ℝ := scale H v • mask H v

theorem norm_sq_pos {H : Finset G} {v : G → ℝ} (hv : ¬ Ignores v H) :
    0 < mask H v ⬝ᵥ mask H v := by
  classical
  have hne : mask H v ≠ 0 := by
    intro h; apply hv; intro z hz
    change z ∈ H at hz
    simpa [mask,hz] using congrFun h z
  exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.mp hne))

/-- Whole-row normalization preserves the outside bids in the units of the
projected valuation class. -/
def normalized (H : Finset G) (v : A → G → ℝ) (i : A) (z : G) : ℝ := scale H (v i) * v i z

/-- The single-item interval condition, expressed without ordering tied bids. -/
def priceTest (H : Finset G) (v : A → G → ℝ) (z : G) : Prop :=
  ∃ (r : A) (l : G → ℤ), ∀ i, i ≠ r → direction H (v i) = direction H (v r) →
    normalized H v i z ≤ StableEF.intUtil (direction H (v r)) l ∧
    StableEF.intUtil (direction H (v r)) l ≤ normalized H v r z

def classOf (H : Finset G) (v : A → G → ℝ) (i : A) : Set.range (fun j => direction H (v j)) :=
  ⟨_,⟨i,rfl⟩⟩

theorem normalized_groups (v : A → G → ℝ) (hv : ∀ i z, 0 ≤ v i z)
    (H : Finset G) (hn : ∀ i, ¬ Ignores (v i) H) :
    ProjectedGroups (normalized H v) H (classOf H v) (fun j => j.val) := by
  classical
  have hs (i) : 0 < scale H (v i) := inv_pos.mpr (Real.sqrt_pos.mpr (norm_sq_pos (hn i)))
  constructor
  · intro i z hz; change z ∈ H at hz; simp [normalized,classOf,direction,mask,hz]
  · rintro ⟨_,i,rfl⟩ z hz; change z ∉ H at hz; simp [direction,mask,hz]
  · rintro ⟨_,i,rfl⟩
    have hq := norm_sq_pos (hn i)
    dsimp only [direction]
    rw [smul_dotProduct,dotProduct_smul]
    change scale H (v i) * (scale H (v i) * _) = 1
    rw [scale, ← mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt hq.le,inv_mul_cancel₀ hq.ne']
  · rintro ⟨_,i,rfl⟩ z
    by_cases hz : z ∈ H <;> simp [direction,mask,hz,mul_nonneg (hs i).le (hv i z)]
  · exact Subtype.val_injective

/-- Full nonzero-projection branch of Theorem 2.1 for the original valuation
matrix and the actual inventory lattice of its restriction to H. -/
theorem nonzero_projection [Nonempty A] (v : A → G → ℝ) (hv : ∀ i z, 0 ≤ v i z)
    (H : Finset G) (hn : ∀ i, ¬ Ignores (v i) H) :
    Sufficient (FeasibleEF v) H ↔
      StableEF.inventoryLattice (StableEF.valuationGroupOf (fun a => restrictRow H (v a)))
        (StableEF.valuationGroupRow (fun a => restrictRow H (v a))) = ⊤ ∧
      ∀ z ∉ H, priceTest H v z := by
  classical
  let J := Set.range (fun i => direction H (v i))
  let f (i : A) : J := ⟨_,⟨i,rfl⟩⟩
  let w (j : J) : G → ℝ := j.val
  have hs (i) : 0 < scale H (v i) := inv_pos.mpr (Real.sqrt_pos.mpr (norm_sq_pos (hn i)))
  have g : ProjectedGroups (normalized H v) H f w := normalized_groups v hv H hn
  have hEq : FeasibleEF (normalized H v) = FeasibleEF v := funext fun k =>
    propext (feasibleEF_rescale v (fun i => scale H (v i)) hs k)
  have hprices (z) : Passes (normalized H v) f w z ↔ priceTest H v z := by
    have eqf (i j) : f i = f j ↔ direction H (v i) = direction H (v j) := Subtype.ext_iff
    simp only [Passes,priceTest,eqf]
    rfl
  have hr := g.sufficient_iff_pure_and_prices
  rw [hEq] at hr
  rw [hr]
  simp only [hprices]
  apply and_congr_left'
  exact (pureEF_iff_restrict v H).trans (StableEF.eventually_all_EF_iff _)

end
end RichCriterion
end FairInventories
