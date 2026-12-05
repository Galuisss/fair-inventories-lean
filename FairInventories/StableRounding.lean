import FairInventories.Basic

namespace FairInventories
namespace StableEF

open scoped BigOperators Topology
open Set

variable {G : Type*} [Fintype G]

noncomputable def realFunctional (a : G → ℝ) : (G → ℝ) →L[ℝ] ℝ :=
  ∑ z, (a z) • ContinuousLinearMap.proj z

@[simp] theorem realFunctional_apply (a x : G → ℝ) :
    realFunctional a x = a ⬝ᵥ x := by simp [realFunctional, dotProduct]

/-- A direction supported on strict interior coordinates permits a two-sided perturbation. -/
theorem exists_small_perturbation (l h y d : G → ℝ)
    (hy : y ∈ Icc l h) (hd : ∀ z, d z ≠ 0 → l z < y z ∧ y z < h z) :
    ∃ ε : ℝ, 0 < ε ∧ (y + ε • d) ∈ Icc l h ∧ (y - ε • d) ∈ Icc l h := by
  have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ z, l z ≤ y z + t * d z ∧ y z + t * d z ≤ h z := by
    rw [Filter.eventually_all]
    intro z
    by_cases hz : d z = 0
    · exact Filter.Eventually.of_forall (by intro t; simpa [hz] using ⟨hy.1 z, hy.2 z⟩)
    · have hc : ContinuousAt (fun t : ℝ => y z + t * d z) 0 := by fun_prop
      have hv := hc.eventually (isOpen_Ioo.mem_nhds (by simpa using hd z hz))
      exact hv.mono fun t ht => ⟨ht.1.le, ht.2.le⟩
  obtain ⟨ε, hε, hp⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε / 2, by positivity, ?_, ?_⟩
  · have hm := hp (y := ε / 2) (by simp [Real.dist_eq, abs_of_pos hε]; linarith)
    exact ⟨fun z => (hm z).1, fun z => (hm z).2⟩
  · have hm := hp (y := -(ε / 2)) (by simp [Real.dist_eq, abs_of_pos hε]; linarith)
    exact ⟨fun z => by simpa [sub_eq_add_neg] using (hm z).1,
      fun z => by simpa [sub_eq_add_neg] using (hm z).2⟩

/-- An extreme point of a box cut by one halfspace has at most one interior coordinate. -/
theorem extreme_box_halfspace (l h e : G → ℝ) (β : ℝ) {y : G → ℝ}
    (hy : y ∈ (Icc l h ∩ {x | e ⬝ᵥ x ≤ β}).extremePoints ℝ) :
    ∀ i j, l i < y i → y i < h i → l j < y j → y j < h j → i = j := by
  classical
  intro i j hli hhi hlj hhj
  by_contra hij
  have hdir : ∃ d : G → ℝ, d ≠ 0 ∧ e ⬝ᵥ d = 0 ∧
      ∀ z, d z ≠ 0 → l z < y z ∧ y z < h z := by
    by_cases hei : e i = 0
    · refine ⟨Pi.single i 1, ?_, by simp [hei], ?_⟩
      · intro hn
        have := congrFun hn i
        simpa using this
      · intro z hz
        by_cases hzi : z = i
        · subst z; exact ⟨hli, hhi⟩
        · exact (hz (by simp [Pi.single_apply, hzi])).elim
    · let d : G → ℝ := Pi.single i (e j) - Pi.single j (e i)
      refine ⟨d, ?_, ?_, ?_⟩
      · intro hn
        have := congrFun hn j
        apply hei
        have hz : -e i = 0 := by simpa [d, Pi.single_apply, hij, Ne.symm hij] using this
        exact neg_eq_zero.mp hz
      · simp [d, dotProduct_sub, dotProduct_single, mul_comm]
      · intro z hz
        by_cases hzi : z = i
        · subst z; exact ⟨hli, hhi⟩
        by_cases hzj : z = j
        · subst z; exact ⟨hlj, hhj⟩
        exact (hz (by simp [d, Pi.single_apply, hzi, hzj])).elim
  obtain ⟨d, hd, he, hint⟩ := hdir
  obtain ⟨ε, hε, hp, hm⟩ := exists_small_perturbation l h y d hy.1.1 hint
  have hep : e ⬝ᵥ (y + ε • d) = e ⬝ᵥ y := by
    simp [dotProduct_add, dotProduct_smul, he]
  have hem : e ⬝ᵥ (y - ε • d) = e ⬝ᵥ y := by
    simp [dotProduct_sub, dotProduct_smul, he]
  have hmid : y ∈ openSegment ℝ (y + ε • d) (y - ε • d) := by
    rw [mem_openSegment_iff_div]
    refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
    ext z
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hp_eq := hy.2 ⟨hp, by change e ⬝ᵥ (y + ε • d) ≤ β; rw [hep]; exact hy.1.2⟩
    ⟨hm, by change e ⬝ᵥ (y - ε • d) ≤ β; rw [hem]; exact hy.1.2⟩ hmid
  apply hd
  ext z
  have hz := congrFun hp_eq z
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz
  have hez : ε * d z = 0 := by linarith
  exact (mul_eq_zero.mp hez).resolve_left hε.ne'

/-- A linear maximizer in a cut box can be chosen with at most one interior coordinate. -/
theorem exists_sparse_box_maximizer (l h a e x : G → ℝ) (β : ℝ)
    (hx : x ∈ Icc l h) (he : e ⬝ᵥ x ≤ β) :
    ∃ y : G → ℝ, y ∈ Icc l h ∧ e ⬝ᵥ y ≤ β ∧ a ⬝ᵥ x ≤ a ⬝ᵥ y ∧
      (∀ i j, l i < y i → y i < h i → l j < y j → y j < h j → i = j) := by
  let P := Icc l h ∩ {y | e ⬝ᵥ y ≤ β}
  have hc : Continuous (fun y : G → ℝ => e ⬝ᵥ y) := by
    unfold dotProduct
    fun_prop
  have hP : IsCompact P := isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  have hn : P.Nonempty := ⟨x, hx, he⟩
  let f := realFunctional a
  have hface : IsExposed ℝ P (f.toExposed P) := ContinuousLinearMap.toExposed.isExposed
  obtain ⟨z, hz, hm⟩ := hP.exists_isMaxOn hn f.continuous.continuousOn
  obtain ⟨y, hy⟩ := (hface.isCompact hP).extremePoints_nonempty ⟨z, hz, hm⟩
  have hext := hface.isExtreme.extremePoints_subset_extremePoints hy
  refine ⟨y, hext.1.1, hext.1.2, ?_, extreme_box_halfspace l h e β hext⟩
  simpa only [f, realFunctional_apply] using hy.1.2 x ⟨hx, he⟩

/-- Grid-box rounding with dimension-independent loss for one linear constraint. -/
theorem exists_box_rounding (l h a e x : G → ℝ) (β D : ℝ)
    (hx : x ∈ Icc l h) (he : e ⬝ᵥ x ≤ β) (hD : 0 ≤ D)
    (hwidth : ∀ z, (h z - l z) * |a z| ≤ D) :
    ∃ r : G → ℝ, r ∈ Icc l h ∧ e ⬝ᵥ r ≤ β ∧ a ⬝ᵥ x ≤ a ⬝ᵥ r + D ∧
      ∀ z, r z = l z ∨ r z = h z := by
  classical
  obtain ⟨y, hy, hey, hay, hsparse⟩ := exists_sparse_box_maximizer l h a e x β hx he
  by_cases hi : ∃ i, l i < y i ∧ y i < h i
  · obtain ⟨i, hli, hhi⟩ := hi
    let b : ℝ := if 0 ≤ e i then l i else h i
    let r : G → ℝ := y + Pi.single i (b - y i)
    have hri : r i = b := by simp [r]
    have hrz : ∀ z, z ≠ i → r z = y z := by intro z hz; simp [r, hz]
    have hb : l i ≤ b ∧ b ≤ h i := by
      dsimp [b]
      split_ifs
      · exact ⟨le_rfl, (hy.1 i).trans (hy.2 i)⟩
      · exact ⟨(hy.1 i).trans (hy.2 i), le_rfl⟩
    have hbox : r ∈ Icc l h := by
      constructor <;> intro z <;> by_cases hz : z = i
      · subst z; simpa [hri] using hb.1
      · rw [hrz z hz]; exact hy.1 z
      · subst z; simpa [hri] using hb.2
      · rw [hrz z hz]; exact hy.2 z
    have hbound : e i * (b - y i) ≤ 0 := by
      dsimp [b]
      split_ifs with h
      · exact mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr (hy.1 i))
      · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (sub_nonneg.mpr (hy.2 i))
    have hered : e ⬝ᵥ r ≤ β := by
      have heq : e ⬝ᵥ r = e ⬝ᵥ y + e i * (b - y i) := by
        simp [r, dotProduct_add, dotProduct_single]
      rw [heq]
      linarith
    have hdist : |y i - b| ≤ h i - l i := by
      rw [abs_le]
      constructor <;> linarith [hy.1 i, hy.2 i, hb.1, hb.2]
    have hloss : a i * (y i - b) ≤ D := calc
      a i * (y i - b) ≤ |a i * (y i - b)| := le_abs_self _
      _ = |a i| * |y i - b| := abs_mul _ _
      _ ≤ |a i| * (h i - l i) := mul_le_mul_of_nonneg_left hdist (abs_nonneg _)
      _ = (h i - l i) * |a i| := mul_comm _ _
      _ ≤ D := hwidth i
    have haeq : a ⬝ᵥ r = a ⬝ᵥ y + a i * (b - y i) := by
      simp [r, dotProduct_add, dotProduct_single]
    refine ⟨r, hbox, hered, ?_, ?_⟩
    · rw [haeq]
      linarith
    · intro z
      by_cases hz : z = i
      · subst z
        rw [hri]
        dsimp [b]
        split_ifs <;> simp
      · rw [hrz z hz]
        by_contra hn
        have hl : l z < y z := lt_of_le_of_ne (hy.1 z) (Ne.symm (not_or.mp hn).1)
        have hh : y z < h z := lt_of_le_of_ne (hy.2 z) (not_or.mp hn).2
        exact hz (hsparse z i hl hh hli hhi)
  · refine ⟨y, hy, hey, hay.trans (le_add_of_nonneg_right hD), ?_⟩
    intro z
    by_contra hn
    exact hi ⟨z, lt_of_le_of_ne (hy.1 z) (Ne.symm (not_or.mp hn).1),
      lt_of_le_of_ne (hy.2 z) (not_or.mp hn).2⟩

/-- Rounding into a prescribed integer coset while retaining a halfspace. -/
theorem exists_grid_rounding (a e x : G → ℝ) (ζ : G → ℤ) (s : ℕ)
    (hs : 0 < s) (β U B : ℝ) (he : e ⬝ᵥ x ≤ β)
    (hU : ∀ z, |x z| ≤ U) (hB : ∀ z, |a z| ≤ B) (hB0 : 0 ≤ B) :
    ∃ y : G → ℤ,
      (∀ z, (s : ℤ) ∣ y z - ζ z) ∧
      e ⬝ᵥ (fun z => (y z : ℝ)) ≤ β ∧
      a ⬝ᵥ x ≤ a ⬝ᵥ (fun z => (y z : ℝ)) + s * B ∧
      (∀ z, |(y z : ℝ)| ≤ U + s) := by
  classical
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  let m : G → ℤ := fun z => ⌊(x z - ζ z) / s⌋
  let q : G → ℤ := fun z => ζ z + (s : ℤ) * m z
  let l : G → ℝ := fun z => q z
  let h : G → ℝ := fun z => (q z : ℝ) + s
  have hl : ∀ z, l z ≤ x z := by
    intro z
    have hf := (Int.floor_le ((x z - ζ z) / s))
    have hm : (s : ℝ) * (m z : ℝ) ≤ x z - ζ z := by
      have := (mul_le_mul_iff_right₀ hsR).2 hf
      simpa only [mul_div_cancel₀ _ hsR.ne'] using this
    dsimp [l, q]
    push_cast
    linarith
  have hh : ∀ z, x z ≤ h z := by
    intro z
    have hf := Int.lt_floor_add_one ((x z - ζ z) / s)
    have hm : x z - ζ z < (s : ℝ) * ((m z : ℝ) + 1) := by
      have := (mul_lt_mul_iff_right₀ hsR).2 hf
      simpa only [mul_div_cancel₀ _ hsR.ne'] using this
    dsimp [h, q]
    push_cast
    linarith
  obtain ⟨r, hr, her, har, hend⟩ := exists_box_rounding l h a e x β (s * B)
    ⟨hl, hh⟩ he (mul_nonneg hsR.le hB0) (by
      intro z
      dsimp [l, h]
      simpa only [add_sub_cancel_left] using mul_le_mul_of_nonneg_left (hB z) hsR.le)
  let y : G → ℤ := fun z => if r z = l z then q z else q z + s
  have hy : ∀ z, (y z : ℝ) = r z := by
    intro z
    dsimp [y]
    split_ifs with hz
    · exact hz.symm
    · have hh' := (hend z).resolve_left hz
      simpa only [Int.cast_add, Int.cast_natCast] using hh'.symm
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · intro z
    dsimp [y, q]
    split_ifs
    · exact ⟨m z, by ring⟩
    · exact ⟨m z + 1, by ring⟩
  · simpa only [hy] using her
  · simpa only [hy] using har
  · intro z
    rw [hy]
    have hbound := hU z
    rw [abs_le] at hbound ⊢
    have hrl := hr.1 z
    have hrh := hr.2 z
    have hlh : h z = l z + s := rfl
    constructor <;> linarith [hl z, hh z]

end StableEF
end FairInventories
