import FairInventories.VirtualMenu
import FairInventories.FixedPool
import FairInventories.MixedSingle

namespace FairInventories.FixedType
open UnitTests

variable {A G : Type*} [Fintype A] [Fintype G] [Nonempty A] [DecidableEq G] [DecidableEq A]

def OnRay (v : A → G → ℝ) (c z : G) : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∀ i, v i z = α * v i c

theorem ray_of_common_unit {v : A → G → ℝ} {J : Set G} {g : G} (h : PhysicalUnit v J g)
    {c z : G} (hc : c ∈ J) (hz : z ∈ J) : OnRay v c z := by
  obtain ⟨m,hm,hmv⟩ := h.2 c hc
  obtain ⟨d,hd,hdv⟩ := h.2 z hz
  exact ⟨d / (m : ℝ), div_pos (by exact_mod_cast hd) (by exact_mod_cast hm), fun i => by
    rw [hmv,hdv]; field_simp⟩

private theorem normalized_two_directions {v : A → G → ℝ} (c z : G) (S : Finset G)
    (hc : c ∈ S) (hz : z ∈ S) (hcpos : ∀ i, 0 < v i c) (hpos : ∃ i, 0 < v i z)
    (hray : ¬ OnRay v c z) : ∃ i j, projectedUnit (v i) S ≠ projectedUnit (v j) S := by
  by_contra! he
  obtain ⟨i,hi⟩ := hpos
  apply hray
  refine ⟨v i z / v i c,div_pos hi (hcpos i),?_⟩
  intro j
  have hz' := congrFun (he i j) z
  have hc' := congrFun (he i j) c
  rw [projectedUnit_agree hz,projectedUnit_agree hz] at hz'
  rw [projectedUnit_agree hc,projectedUnit_agree hc] at hc'
  let a := projectionScale (v i) S
  let b := projectionScale (v j) S
  have hi0 := (projectionScale_pos (v i) S).ne'
  have hj0 := (projectionScale_pos (v j) S).ne'
  have hratio : v i z / v i c = v j z / v j c := calc
    _ = (a * v i z) / (a * v i c) := by field_simp [a,hi0,(hcpos i).ne']
    _ = (b * v j z) / (b * v j c) := by rw [show a*v i z = b*v j z from hz',show a*v i c = b*v j c from hc']
    _ = _ := by field_simp [b,hj0,(hcpos j).ne']
  rw [hratio,div_mul_cancel₀ _ (hcpos j).ne']

/-- A fixed nonproportional column on an infeasible slice has stock strictly
below the explicit R of Section 4, even when the other growing types are much
more numerous than the prescribed coin. -/
theorem small_on_failing_slice (v : A → G → ℝ) (hv : ∀ i z, 0 ≤ v i z)
    (hv1 : ∀ i z, v i z ≤ 1) (live : ∀ z, ∃ i, 0 < v i z)
    (η σ : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (hs : 0 < σ) (hs1 : σ ≤ 1)
    (hp : ∀ i z, 0 < v i z → η ≤ v i z) (c : G) (hc : ∀ i, 0 < v i c)
    (hsep : MixedSeparated v c σ) (k : ℕ → G → ℕ) (J : Set G) (hcJ : c ∈ J)
    (hsl : OnSlice k J) (hf : ∀ n, ¬ FeasibleEFX v (k n))
    (g : G) (hg : g ∈ J) (hu : PhysicalUnit v J g) (z : G) (hz : ¬ OnRay v c z) :
    k 0 z < R (Fintype.card A) (mixedB η) σ := by
  classical
  by_contra! hR
  have hzJ : z ∉ J := fun h => hz (ray_of_common_unit hu hcJ h)
  have hne : g ≠ z := fun he => hzJ (he ▸ hg)
  let S := insert z J.toFinite.toFinset
  have hSmem (j : G) : j ∈ S ↔ j = z ∨ j ∈ J := by simp [S]
  have hgS := (hSmem g).mpr (Or.inr hg)
  have hcS := (hSmem c).mpr (Or.inr hcJ)
  have hzS := (hSmem z).mpr (Or.inl rfl)
  let F (j : G) := if j ∈ J then 0 else k 0 j
  let s (i : A) := projectionScale (v i) S
  let w (i : A) (j : G) := s i * v i j
  let u (i : A) := projectedUnit (v i) S
  have he (i j) (h : j ∈ S) : w i j = u i j := (projectedUnit_agree h).symm
  have hpos (i : A) : 0 < s i := projectionScale_pos _ _
  have hus (i : A) : u i ⬝ᵥ u i = 1 := projectedUnit_self (projectedSize_pos hgS (hu.1 i).ne')
  let b := mixedB η
  have hb : 1 ≤ b := mixedB_one_le hη hη1
  have hbpay : 1 ≤ (b:ℝ)*η := (div_le_iff₀ hη).mp (Nat.le_ceil (1/η))
  have ratio (i : A) (j l : G) (_ : j ∈ S) (_ : l ∈ S) (hl : 0 < w i l) : w i j ≤ b*w i l := by
    have hvl : 0 < v i l := pos_of_mul_pos_right hl (hpos i).le
    have hh := (hv1 i j).trans (hbpay.trans (mul_le_mul_of_nonneg_left (hp _ _ hvl) (Nat.cast_nonneg b)))
    dsimp [w]; rw [mul_left_comm (b:ℝ)]; exact mul_le_mul_of_nonneg_left hh (hpos i).le
  have dex (j : G) : ∃ m : ℕ, j ∈ J → ∀ a, v a j = m*v a g := by
    by_cases hj : j ∈ J
    · obtain ⟨m,_,hm⟩ := hu.2 j hj; exact ⟨m,fun _ => hm⟩
    · exact ⟨0,fun h => (hj h).elim⟩
  choose m hm using dex
  have prep := prepare_distinguished_stock w u S g z hgS hzS hne F
    (fun j hj hjz => by simp [F,((hSmem j).mp hj).resolve_left hjz])
    (fun i j => mul_nonneg (hpos i).le (hv i j)) hus (fun i => projectedUnit_nonneg (hv i) S)
    (fun i j hj => by simp [u,projectedUnit,hj]) he (fun i => mul_pos (hpos i) (hu.1 i))
    ((live z).imp fun i hi => mul_pos (hpos i) hi) (normalized_two_directions c z S hcS hzS hc (live _) hz)
    b hb ratio σ hs hs1 (fun i j hh => hsep S hcS i j (fun h => by change u i = 0 at h; simpa [h] using hus i)
      (fun h => by change u j = 0 at h; simpa [h] using hus j) hh) m
    (fun i j hj hjz => by simp [w,hm j (((hSmem j).mp hj).resolve_left hjz) i,mul_left_comm])
    (by simpa [F,hzJ,b] using hR)
  obtain ⟨M,hM⟩ := prep
  apply fixed_pool_obstruction v hv J g hg hu k hsl hf F (by intro j hj; simp [F,hj]) (by intro j hj; simp [F,hj])
  refine ⟨M,fun N hN => (feasibleEFX_row_scale_iff v s hpos _).mp (hM _ ?_ ?_)⟩
  · simpa [UnitCoin.stock] using hN
  · intro j hj; have hne' : j ≠ g := by simpa using hj
    simp [UnitCoin.stock,hne']

end FairInventories.FixedType
