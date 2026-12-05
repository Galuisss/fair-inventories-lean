import FairInventories.MixedSingle
import FairInventories.Unenvied

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G] [Nonempty A] [Nonempty G]

noncomputable section
open Classical

def rowMax (u : G → ℝ) := Finset.univ.sup' Finset.univ_nonempty u

def rowMultiplier (u : G → ℝ) : ℝ := if 0 < rowMax u then (rowMax u)⁻¹ else 1

def rowNormalized (v : A → G → ℝ) (i : A) (z : G) := rowMultiplier (v i) * v i z

theorem rowMultiplier_pos (u : G → ℝ) : 0 < rowMultiplier u := by
  unfold rowMultiplier; split <;> positivity

theorem rowNormalized_bounds (v : A → G → ℝ) (hv : ∀ i z, 0 ≤ v i z) (i z) :
    0 ≤ rowNormalized v i z ∧ rowNormalized v i z ≤ 1 := by
  have hmax : v i z ≤ rowMax (v i) := Finset.le_sup' _ (Finset.mem_univ z)
  refine ⟨mul_nonneg (rowMultiplier_pos _).le (hv _ _),?_⟩
  unfold rowNormalized rowMultiplier; split
  · rename_i h
    exact (inv_mul_le_one₀ h).mpr hmax
  · simp only [one_mul]; linarith

/-- Least positive value in the normalized profile, with default one on a zero matrix. -/
def eta (v : A → G → ℝ) : ℝ :=
  let S := insert 1 (((Finset.univ : Finset (A × G)).image (fun (i,z) => v i z)).filter (0 < ·))
  S.min' (Finset.insert_nonempty ..)

theorem eta_bounds (v : A → G → ℝ) : 0 < eta v ∧ eta v ≤ 1 := by
  unfold eta
  refine ⟨?_, Finset.min'_le _ _ (Finset.mem_insert_self ..)⟩
  have h := Finset.min'_mem _ (Finset.insert_nonempty (1 : ℝ)
    (((Finset.univ : Finset (A × G)).image (fun (i,z) => v i z)).filter (0 < ·)))
  rcases Finset.mem_insert.mp h with h | h
  · rw [h]; norm_num
  · exact (Finset.mem_filter.mp h).2

theorem eta_le_entry (v : A → G → ℝ) (i z) (h : 0 < v i z) : eta v ≤ v i z := by
  unfold eta
  exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨(i,z),Finset.mem_univ _,rfl⟩,h⟩))

def gapTuples (v : A → G → ℝ) (c : G) : Finset (Finset G × A × A) :=
  Finset.univ.filter fun (J,a,b) => c ∈ J ∧ projectedUnit (v a) J ≠ 0 ∧
    projectedUnit (v b) J ≠ 0 ∧ projectedUnit (v a) J ≠ projectedUnit (v b) J

def gap (v : A → G → ℝ) (p : Finset G × A × A) : ℝ :=
  1 - projectedUnit (v p.2.1) p.1 ⬝ᵥ projectedUnit (v p.2.2) p.1

def gamma (v : A → G → ℝ) (c : G) : ℝ :=
  (insert 1 ((gapTuples v c).image (gap v))).min' (Finset.insert_nonempty ..)

private theorem gap_pos (v : A → G → ℝ) {c : G} {p : Finset G × A × A} (h : p ∈ gapTuples v c) :
    0 < gap v p := by
  rcases p with ⟨J,a,b⟩
  obtain ⟨_,ha,hb,hab⟩ := (Finset.mem_filter.mp h).2
  have pos (i : A) (h : projectedUnit (v i) J ≠ 0) : 0 < projectedSize (v i) J := by
    apply lt_of_le_of_ne (Real.sqrt_nonneg _)
    intro hz; change 0 = projectedSize (v i) J at hz
    apply h; ext z; simp [projectedUnit,← hz]
  let u := projectedUnit (v a) J
  let w := projectedUnit (v b) J
  have hd : 0 < (u-w) ⬝ᵥ (u-w) := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr hab)))
  have hu := projectedUnit_self (pos a ha)
  have hw := projectedUnit_self (pos b hb)
  change u ⬝ᵥ u = 1 at hu; change w ⬝ᵥ w = 1 at hw
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,hu,hw,dotProduct_comm w] at hd
  change 0 < 1-u ⬝ᵥ w; linarith

theorem gamma_bounds (v : A → G → ℝ) (c : G) : 0 < gamma v c ∧ gamma v c ≤ 1 := by
  unfold gamma
  refine ⟨?_,Finset.min'_le _ _ (Finset.mem_insert_self ..)⟩
  have h := Finset.min'_mem _ (Finset.insert_nonempty (1 : ℝ) ((gapTuples v c).image (gap v)))
  rcases Finset.mem_insert.mp h with he | hm
  · rw [he]; norm_num
  · obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hm; rw [← he]; exact gap_pos v hp

theorem gamma_separated (v : A → G → ℝ) (c : G) : MixedSeparated v c (Real.sqrt (gamma v c)) := by
  intro J hc a b ha hb hab
  rw [Real.sq_sqrt (gamma_bounds v c).1.le]
  unfold gamma
  apply Finset.min'_le
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨(J,a,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,ha,hb,hab⟩,rfl⟩)

/-- If no live type has mixed support, a cheapest live column by total value
has full support and every live column has a bid at least one in its units. -/
theorem choose_full_column (v : A → G → ℝ) (hv : ∀ i z, 0 ≤ v i z)
    (hlive : ∃ z i, 0 < v i z) (hfull : ∀ z, (∃ i, 0 < v i z) → ∀ i, 0 < v i z) :
    ∃ c, (∀ i, 0 < v i c) ∧ ∀ z, (∃ i, 0 < v i z) → ∃ i, v i c ≤ v i z := by
  let S := Finset.univ.filter (fun z => ∃ i, 0 < v i z)
  have hS : S.Nonempty := by obtain ⟨z,i,h⟩ := hlive; exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,h⟩⟩
  obtain ⟨c,hc,hmin⟩ := Finset.exists_min_image S (fun z => ∑ i, v i z) hS
  refine ⟨c,hfull _ (Finset.mem_filter.mp hc).2,?_⟩
  intro z hz; by_contra! h
  have hh := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
  exact hh.not_ge (hmin z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩))

end
end FairInventories
