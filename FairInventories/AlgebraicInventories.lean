import FairInventories.EffectiveBudgets
import FairInventories.FieldDescription
import FairInventories.EffectiveRootRational
import FairInventories.MixedGeneral

namespace FairInventories.Effective
open IntegerLinear EffectiveBasis.AlgebraicInput

variable {A G K : Type*} [Fintype A] [Fintype G] [DecidableEq G]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- A computable positive row scaling to values in [0,1]. -/
def scaleToUnit (v : A → G → K) (a : A) : K := (1 + ∑ z, v a z)⁻¹
def boundedRows (v : A → G → K) (a : A) (z : G) := scaleToUnit v a * v a z

theorem scaleToUnit_pos (v : A → G → K) (hv : ∀ a z, 0 ≤ v a z) (a) : 0 < scaleToUnit v a :=
  inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun z _ => hv a z)))

theorem boundedRows_bounds (v : A → G → K) (hv : ∀ a z, 0 ≤ v a z) (a z) :
    0 ≤ boundedRows v a z ∧ boundedRows v a z ≤ 1 := by
  refine ⟨mul_nonneg (scaleToUnit_pos v hv a).le (hv a z),?_⟩
  apply (inv_mul_le_one₀ (add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun z _ => hv a z)))).mpr
  exact (Finset.single_le_sum (f := v a) (fun j _ => hv a j) (Finset.mem_univ z)).trans
    (le_add_of_nonneg_left zero_le_one)

def numPositive (v : A → G → K) (c : G) := (Finset.univ.filter fun a => 0 < v a c).card
def numZero (v : A → G → K) (c : G) := (Finset.univ.filter fun a => v a c = 0).card

def mixedBound (v : A → G → K) (c : G) := rationalMixedM (Fintype.card A) (numPositive v c)
    (numZero v c) (Fintype.card G) (entryLower (boundedRows v)) (separationLower (boundedRows v))

theorem boundedRows_separated (e : K →+* ℝ) (he : StrictMono e) (v : A → G → K) (hv : ∀ a z, 0 ≤ v a z)
    (c : G) : MixedSeparated (fun i z => e (boundedRows v i z)) c (separationLower (boundedRows v)) := by
  intro J _ i j
  exact separationLower_spec e he (boundedRows v) (fun a z => (boundedRows_bounds v hv a z).1) J i j

theorem embedded_boundedRows_bounds (e : K →+* ℝ) (he : StrictMono e)
    (v : A → G → K) (hv : ∀ a z, 0 ≤ v a z) (a z) :
    0 ≤ e (boundedRows v a z) ∧ e (boundedRows v a z) ≤ 1 := by
  exact ⟨by simpa using he.monotone (boundedRows_bounds v hv a z).1,
    by simpa using he.monotone (boundedRows_bounds v hv a z).2⟩

theorem embedded_boundedRows_pos (e : K →+* ℝ) (he : StrictMono e)
    (v : A → G → K) (hv : ∀ a z, 0 ≤ v a z) (a z) :
    0 < e (boundedRows v a z) ↔ 0 < v a z := by
  rw [← map_zero e, he.lt_iff_lt]
  exact mul_pos_iff_of_pos_left (scaleToUnit_pos v hv a)

theorem embedded_boundedRows_zero (e : K →+* ℝ)
    (v : A → G → K) (hv : ∀ a z, 0 ≤ v a z) (a z) :
    e (boundedRows v a z) = 0 ↔ v a z = 0 := by
  rw [← map_zero e, e.injective.eq_iff]
  exact mul_eq_zero.trans (or_iff_right (scaleToUnit_pos v hv a).ne')

theorem numPositive_embedded_boundedRows (e : K →+* ℝ) (he : StrictMono e)
    (v : A → G → K) (hv : ∀ a z, 0 ≤ v a z) (c : G) :
    Fintype.card {a : A // 0 < e (boundedRows v a c)} = numPositive v c := by
  classical
  simp only [Fintype.card_subtype, numPositive]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact embedded_boundedRows_pos e he v hv a c

theorem numZero_embedded_boundedRows (e : K →+* ℝ)
    (v : A → G → K) (hv : ∀ a z, 0 ≤ v a z) (c : G) :
    Fintype.card {a : A // e (boundedRows v a c) = 0} = numZero v c := by
  classical
  simp only [Fintype.card_subtype, numZero]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact embedded_boundedRows_zero e v hv a c

theorem numNonpositive_embedded_boundedRows (e : K →+* ℝ) (he : StrictMono e)
    (v : A → G → K) (hv : ∀ a z, 0 ≤ v a z) (c : G) :
    Fintype.card {a : A // ¬ 0 < e (boundedRows v a c)} = numZero v c := by
  classical
  simp only [Fintype.card_subtype, numZero]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, embedded_boundedRows_pos e he v hv]
  exact ⟨fun hn => le_antisymm (not_lt.mp hn) (hv a c), fun hz => by simp [hz]⟩

theorem mixedBound_correct (e : K →+* ℝ) (he : StrictMono e)
    (v : A → G → K) (hv : ∀ a z, 0 ≤ v a z) (c : G)
    (hmixed : (∃ a, 0 < v a c) ∧ ∃ a, v a c = 0) (k : G → ℕ)
    (hk : mixedBound v c ≤ k c) : FeasibleEFX (fun a z => e (v a z)) k := by
  classical
  let w := fun a z => e (boundedRows v a z)
  have hwMixed : MixedColumn w c := by
    obtain ⟨a, ha⟩ := hmixed.1
    obtain ⟨i, hi⟩ := hmixed.2
    exact ⟨⟨a, (embedded_boundedRows_pos e he v hv a c).mpr ha⟩,
      ⟨i, (embedded_boundedRows_zero e v hv i c).mpr hi⟩⟩
  have hfeas : FeasibleEFX w k := by
    apply feasibleEFX_mixed_coin_rat w c (entryLower (boundedRows v)) (separationLower (boundedRows v))
      (entryLower_bounds _).1 (entryLower_bounds _).2
      (separationLower_bounds _).1 (separationLower_bounds _).2
      (fun a z => (embedded_boundedRows_bounds e he v hv a z).1)
      (fun a z => (embedded_boundedRows_bounds e he v hv a z).2)
      (entryLower_spec e he (boundedRows v)) hwMixed (boundedRows_separated e he v hv c) k
    simpa only [w, numPositive_embedded_boundedRows e he v hv,
      numNonpositive_embedded_boundedRows e he v hv, mixedBound] using hk
  have hscale (a : A) : 0 < e (scaleToUnit v a) := by
    simpa using he (scaleToUnit_pos v hv a)
  apply (feasibleEFX_row_scale_iff (fun a z => e (v a z))
    (fun a => e (scaleToUnit v a)) hscale k).mp
  simpa only [w, boundedRows, map_mul] using hfeas

variable {n t : ℕ} [NeZero n]

def rootRecognizesRat (D : RootData) : RecognizesRat (RootField D) :=
  ⟨ratValue? D,fun x q => (ratValue_eq_some_iff D x q).trans eq_comm⟩

/-- The stocks used by the effective slice decomposition, computed directly
from polynomial representatives in the common ordered number field. -/
def rootBudget (D : RootData) (v : Fin n → Fin t → RootField D) : Fin t → ℕ :=
  mixedBound (fillZero v)

theorem rootBudget_correct (D : RootData) (v : Fin n → Fin t → RootField D)
    (hv : ∀ i z, 0 ≤ v i z) (z : Fin t) (hz : ∃ i, fillZero v i z = 0)
    (k : Fin t → ℕ) (hk : rootBudget D v z ≤ k z) :
    FeasibleEFX (fun i z => embed D (fillZero v i z)) k :=
  mixedBound_correct (embed D) (strictMono_embed D) (fillZero v) (fill_nonneg v hv) z
    ⟨fill_live v z, hz⟩ k hk

def rootFormula (D : RootData) (v : Fin n → Fin t → RootField D) (hv : ∀ i z, 0 ≤ v i z) : Formula t :=
  description (embed D) (strictMono_embed D) (rootRecognizesRat D) v hv (rootBudget D v) (rootBudget_correct D v hv)

def rootThreshold (D : RootData) (v : Fin n → Fin t → RootField D) (hv : ∀ i z, 0 ≤ v i z)
    (H : Finset (Fin t)) : Option ℕ := Minimum.compute (rootFormula D v hv) H

theorem rootThreshold_spec (D : RootData) (v : Fin n → Fin t → RootField D) (hv : ∀ i z, 0 ≤ v i z)
    (H : Finset (Fin t)) :
    (rootThreshold D v hv H = none ↔ ¬ Sufficient (FeasibleEFX (fun i z => embed D (v i z))) H) ∧
    ∀ m, rootThreshold D v hv H = some m ↔ IsLeast
      {M | ∀ k, (∀ z ∈ H, M ≤ k z) → FeasibleEFX (fun i z => embed D (v i z)) k} m := by
  let P := rootFormula D v hv
  have hP : P.eval = FeasibleEFX (fun i z => embed D (v i z)) := funext fun k => propext
    (description_spec (embed D) (strictMono_embed D) (rootRecognizesRat D) v hv (rootBudget D v) (rootBudget_correct D v hv) k)
  change (Minimum.compute P H = none ↔ _) ∧ ∀ m, Minimum.compute P H = some m ↔ _
  rw [← hP]
  refine ⟨?_,fun m => ?_⟩
  · exact Minimum.none_iff P H
  · exact Minimum.some_iff P H m

end FairInventories.Effective
