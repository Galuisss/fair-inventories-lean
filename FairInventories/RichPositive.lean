import FairInventories.RichZero
import FairInventories.MixedSeparation
import FairInventories.StableLattice

namespace FairInventories

variable {A I G : Type*} [Fintype A] [Fintype I] [Fintype G]

/-- Rows are in projected Euclidean units. Representatives are extended by zero
outside the selected set, so their integer utility image is the transfer group. -/
structure ProjectedGroups (v : A → G → ℝ) (H : Set G) (f : A → I) (w : I → G → ℝ) : Prop where
  agree : ∀ a z, z ∈ H → v a z = w (f a) z
  off : ∀ i z, z ∉ H → w i z = 0
  unit : ∀ i, w i ⬝ᵥ w i = 1
  nonneg : ∀ i z, 0 ≤ w i z
  distinct : Function.Injective w

namespace ProjectedGroups

variable {v : A → G → ℝ} {H : Set G} {f : A → I} {w : I → G → ℝ}
variable (g : ProjectedGroups v H f w)
include g

theorem transfer_util (a : A) (x : G → ℕ) (h : ∀ z ∉ H, x z = 0) :
    util (v a) x = util (w (f a)) x := by
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : z ∈ H
  · rw [g.agree a z hz]
  · simp [h z hz]

theorem uniform_separation : ∃ σ : ℝ, 0 < σ ∧
    ∀ i j, i ≠ j → σ ^ 2 ≤ 1 - w i ⬝ᵥ w j := by
  classical
  let gap (p : I × I) := if p.1 = p.2 then 1 else 1 - w p.1 ⬝ᵥ w p.2
  have hgap (p : I × I) : 0 < gap p := by
    rcases p with ⟨i,j⟩
    by_cases hij : i = j
    · simp [gap,hij]
    have hn : w i - w j ≠ 0 := sub_ne_zero.mpr (g.distinct.ne hij)
    have hp : 0 < (w i - w j) ⬝ᵥ (w i - w j) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun z _ => mul_self_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.mp hn))
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, g.unit, g.unit, dotProduct_comm (w j)] at hp
    simp only [gap, ite_eq_right hij]; linarith
  by_cases h : Nonempty I
  · let _ := h
    obtain ⟨p, _, hm⟩ := Finset.exists_min_image Finset.univ gap Finset.univ_nonempty
    refine ⟨Real.sqrt (gap p),Real.sqrt_pos.mpr (hgap p), ?_⟩
    intro i j hij
    rw [Real.sq_sqrt (hgap p).le]
    simpa [gap,hij] using hm (i,j) (Finset.mem_univ _)
  · exact ⟨1,one_pos,fun i => (h ⟨i⟩).elim⟩

/-- A bounded tentative allocation need only satisfy comparisons within each
projected class. Additional selected goods can repair all cross-class comparisons. -/
theorem repair (x : A → G → ℕ) (he : ∀ i j, f i = f j → util (v i) (x j) ≤ util (v i) (x i)) :
    ∃ y, EF v y ∧ ∀ i z, z ∉ H → y i z = x i z := by
  classical
  let T := ∑ i, ∑ j, |util (v i) (x j) - util (v i) (x i)|
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨σ,hσ,hgap⟩ := g.uniform_separation
  obtain ⟨b,hb,_,hs⟩ := exists_positive_separating_menu w T σ _ g.unit g.nonneg hT hσ hgap
    (Nat.le_ceil _)
  have hout (i : I) (z : G) (hz : z ∉ H) : b i z = 0 := by
    by_contra hn
    simpa [g.off i z hz] using hs i z (Nat.pos_of_ne_zero hn)
  refine ⟨fun i => x i + b (f i), ?_, ?_⟩
  · intro i j
    rw [util_add,util_add,g.transfer_util _ _ (hout _),g.transfer_util _ _ (hout _)]
    by_cases hij : f i = f j
    · simpa only [hij, add_le_add_iff_right] using he i j hij
    · have h1 := Finset.single_le_sum (f := fun j => |util (v i) (x j) - util (v i) (x i)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      have h2 := Finset.single_le_sum (f := fun i => ∑ j, |util (v i) (x j) - util (v i) (x i)|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have hbound : util (v i) (x j) - util (v i) (x i) ≤ T := (le_abs_self _).trans (h1.trans h2)
      linarith [hb _ _ hij]
  · intro i z hz; simp [hout _ _ hz]

theorem util_one_outside {z : G} (hz : z ∉ H) (i : A) (b : G → ℕ)
    (hb : ∀ j ∉ H, j ≠ z → b j = 0) :
    util (v i) b = util (w (f i)) b + v i z * b z := by
  classical
  calc
    _ = ∑ j, (w (f i) j * (b j : ℝ) + if j = z then v i z * b z else 0) := by
      apply Finset.sum_congr rfl; intro j _
      by_cases hjz : j = z
      · subst j; simp [g.off _ _ hz]
      by_cases hj : j ∈ H
      · simp [hjz, g.agree i j hj]
      · simp [hjz, hb j hj hjz]
    _ = _ := by simp [util, Finset.sum_add_distrib]

end ProjectedGroups

/-- A recipient and an attainable transfer between the recipient's bid and
every other bid in the recipient's class. Singleton classes pass automatically. -/
def Passes (v : A → G → ℝ) (f : A → I) (w : I → G → ℝ) (z : G) : Prop :=
  ∃ (r : A) (l : G → ℤ), ∀ i, i ≠ r → f i = f r →
    v i z ≤ StableEF.intUtil (w (f r)) l ∧ StableEF.intUtil (w (f r)) l ≤ v r z

private theorem unique_item {x : A → ℕ} (h : ∑ i, x i = 1) :
    ∃ r, x r = 1 ∧ ∀ i, i ≠ r → x i = 0 := by
  classical
  have ex : ∃ r, 0 < x r := by
    by_contra! hall
    simp [fun i => Nat.eq_zero_of_le_zero (hall i)] at h
  obtain ⟨r,hr⟩ := ex
  have hs := Finset.sum_erase_add Finset.univ x (Finset.mem_univ r)
  have hr1 : x r = 1 := by omega
  refine ⟨r,hr1,?_⟩
  intro i hi
  have := Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _)
    (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩ : i ∈ Finset.univ.erase r)
  omega

namespace ProjectedGroups

variable {v : A → G → ℝ} {H : Set G} {f : A → I} {w : I → G → ℝ}
variable (g : ProjectedGroups v H f w)
include g

theorem passes_of_single {z : G} (hz : z ∉ H) [DecidableEq G]
    {k : G → ℕ} (hk : FeasibleEF v k) (hs : ∀ j ∉ H, k j = if j = z then 1 else 0) :
    Passes v f w z := by
  classical
  obtain ⟨x,hc,he⟩ := hk
  obtain ⟨r,hr,hrest⟩ := unique_item (show (∑ a, x a z) = 1 by simpa [hs z hz] using hc z)
  have parts (i a : A) : util (v i) (x a) = util (w (f i)) (x a) + v i z * x a z := by
    apply g.util_one_outside hz
    intro j hj hjz
    have hu := Finset.single_le_sum (f := fun i => x i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    rw [hc j, hs j hj, ite_eq_right hjz] at hu
    exact Nat.eq_zero_of_le_zero hu
  by_cases h : ∃ a, a ≠ r ∧ f a = f r
  · obtain ⟨a,ha,haf⟩ := h
    let l : G → ℤ := (fun j => (x a j : ℤ)) - (fun j => (x r j : ℤ))
    have hl : StableEF.intUtil (w (f r)) l = util (w (f r)) (x a) - util (w (f r)) (x r) := by
      simp [l,StableEF.intUtil_sub]
    refine ⟨r,l,?_⟩
    intro i hi hif
    have hia := he i a
    have hai := he a i
    have hir := he i r
    have hra := he r a
    simp only [parts,hr,hrest _ ha,hrest _ hi,haf,hif,Nat.cast_zero,Nat.cast_one,
      mul_zero,mul_one,add_zero] at hia hai hir hra
    rw [hl]; constructor <;> linarith
  · exact ⟨r,0,fun i hi hif => (h ⟨i,hi,hif⟩).elim⟩

theorem single_of_passes {z : G} (hz : z ∉ H) [DecidableEq G] (hp : Passes v f w z) :
    ∃ k, FeasibleEF v k ∧ ∀ j ∉ H, k j = if j = z then 1 else 0 := by
  classical
  obtain ⟨r,l,hl⟩ := hp
  let plus (j : G) := if j ∈ H then (l j).toNat else 0
  let minus (j : G) := if j ∈ H then (-l j).toNat else 0
  let unit (j : G) : ℕ := if j = z then 1 else 0
  let x (i : A) := if i = r then minus + unit else plus
  have hunit (i : A) : util (v i) unit = v i z := by simp [unit,util,mul_ite]
  have hplus {i : A} : util (v i) plus = util (w (f i)) plus :=
    g.transfer_util _ _ (by intro j hj; simp [plus,hj])
  have hminus {i : A} : util (v i) minus = util (w (f i)) minus :=
    g.transfer_util _ _ (by intro j hj; simp [minus,hj])
  have hdiff (i : I) :
      StableEF.intUtil (w i) l = util (w i) plus - util (w i) minus := by
    unfold StableEF.intUtil util
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    by_cases hj : j ∈ H
    · simp only [plus,minus,ite_eq_left hj,← mul_sub]
      congr 1
      exact_mod_cast (show l j = ((l j).toNat : ℤ) - ((-l j).toNat : ℤ) by omega)
    · simp [g.off _ _ hj]
  have within (i j : A) (hij : f i = f j) : util (v i) (x j) ≤ util (v i) (x i) := by
    by_cases hi : i = r
    · subst i
      by_cases hj : j = r
      · simp [hj]
      · have hh := (hl j hj hij.symm).2
        simp only [x, ite_eq_right hj, ite_eq_left rfl, util_add,hunit,hplus,hminus]
        rw [hdiff] at hh; linarith
    · by_cases hj : j = r
      · subst j
        have hh := (hl i hi hij).1
        simp only [x,ite_eq_right hi,ite_eq_left rfl,util_add,hunit,hplus,hminus,hij]
        rw [hdiff] at hh; linarith
      · simp [x,hi,hj]
  obtain ⟨y,he,hy⟩ := g.repair x within
  refine ⟨fun j => ∑ i, y i j, ⟨y,fun _ => rfl,he⟩,?_⟩
  intro j hj
  change (∑ i, y i j) = _
  rw [Finset.sum_eq_single r]
  · simp [hy _ _ hj,x,minus,unit,hj]
  · intro i _ hi; simp [hy _ _ hj,x,hi,plus,hj]
  · simp

theorem sufficient_iff_pure_and_prices [Nonempty A] :
    Sufficient (FeasibleEF v) H ↔
      (∃ M : ℕ, ∀ k, (∀ z ∈ H, M ≤ k z) → (∀ z ∉ H, k z = 0) → FeasibleEF v k) ∧
      ∀ z ∉ H, Passes v f w z := by
  classical
  rw [sufficientEF_iff_single_items]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h z hz; obtain ⟨k,hk,hc⟩ := h z hz; exact g.passes_of_single hz hk hc
  · intro h z hz; exact g.single_of_passes hz (h z hz)

end ProjectedGroups
end FairInventories
