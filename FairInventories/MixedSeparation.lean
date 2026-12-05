import FairInventories.StableRounding

namespace FairInventories

open scoped BigOperators

variable {G : Type*} [Fintype G]

/-- Integer rounding under one linear inequality loses at most the largest
absolute objective coefficient, independently of the number of types. -/
theorem exists_integer_halfspace_rounding (a e x : G → ℝ) (β D : ℝ)
    (he : e ⬝ᵥ x ≤ β) (hD : 0 ≤ D) (ha : ∀ z, |a z| ≤ D) :
    ∃ y : G → ℤ,
      e ⬝ᵥ (fun z => (y z : ℝ)) ≤ β ∧
      a ⬝ᵥ x ≤ a ⬝ᵥ (fun z => (y z : ℝ)) + D ∧
      ∀ z, ⌊x z⌋ ≤ y z ∧ y z ≤ ⌈x z⌉ := by
  classical
  let l : G → ℝ := fun z => (⌊x z⌋ : ℤ)
  let h : G → ℝ := fun z => (⌈x z⌉ : ℤ)
  have hx : x ∈ Set.Icc l h :=
    ⟨fun z => Int.floor_le (x z), fun z => Int.le_ceil (x z)⟩
  have hwidth : ∀ z, (h z - l z) * |a z| ≤ D := by
    intro z
    have hw : h z - l z ≤ 1 := by
      have hc := Int.ceil_le_floor_add_one (x z)
      have hc' : ((⌈x z⌉ : ℤ) : ℝ) ≤ ((⌊x z⌋ : ℤ) : ℝ) + 1 := by exact_mod_cast hc
      dsimp [h, l]
      linarith
    calc
      _ ≤ 1 * |a z| := mul_le_mul_of_nonneg_right hw (abs_nonneg _)
      _ ≤ D := by simpa using ha z
  obtain ⟨r, hr, her, har, hends⟩ :=
    StableEF.exists_box_rounding l h a e x β D hx he hD hwidth
  let y : G → ℤ := fun z => if r z = l z then ⌊x z⌋ else ⌈x z⌉
  have hy : (fun z => (y z : ℝ)) = r := by
    ext z
    dsimp [y]
    split_ifs with hz
    · exact hz.symm
    · exact ((hends z).resolve_left hz).symm
  refine ⟨y, by simpa only [hy] using her, by simpa only [hy] using har, ?_⟩
  intro z
  constructor
  · have := hr.1 z
    rw [← hy] at this
    dsimp [l] at this
    exact_mod_cast this
  · have := hr.2 z
    rw [← hy] at this
    dsimp [h] at this
    exact_mod_cast this

theorem abs_coord_le_one_of_dot_self_eq_one {u : G → ℝ}
    (hu : u ⬝ᵥ u = 1) (z : G) : |u z| ≤ 1 := by
  have hz : u z * u z ≤ u ⬝ᵥ u :=
    Finset.single_le_sum (fun i _ => mul_self_nonneg (u i)) (Finset.mem_univ z)
  rw [hu] at hz
  rw [abs_le]
  constructor <;> nlinarith

/-- A bounded integer offer separates two unit directions by `T` in both
directions. This is the ordinary reference-menu construction of Appendix D. -/
theorem exists_integer_separator (u v : G → ℝ) (T σ : ℝ) (H : ℕ)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (hT : 0 ≤ T) (hσ : 0 < σ) (hsep : σ ^ 2 ≤ 1 - u ⬝ᵥ v)
    (hH : Real.sqrt 2 * (T + 1) / σ ≤ H) :
    ∃ y : G → ℤ, T ≤ u ⬝ᵥ (fun z => (y z : ℝ)) ∧
      v ⬝ᵥ (fun z => (y z : ℝ)) ≤ -T ∧ ∀ z, |(y z : ℝ)| ≤ H := by
  let d : ℝ := 1 - u ⬝ᵥ v
  have hd : 0 < d := lt_of_lt_of_le (sq_pos_of_pos hσ) hsep
  let x : G → ℝ := fun z => (T + 1) / d * (u z - v z)
  have huv : v ⬝ᵥ u = u ⬝ᵥ v := dotProduct_comm _ _
  have hux : u ⬝ᵥ x = T + 1 := by
    change u ⬝ᵥ (((T + 1) / d) • (u - v)) = T + 1
    rw [dotProduct_smul, dotProduct_sub, hu]
    change (T + 1) / d * d = T + 1
    exact div_mul_cancel₀ _ hd.ne'
  have hvx : v ⬝ᵥ x = -(T + 1) := by
    change v ⬝ᵥ (((T + 1) / d) • (u - v)) = -(T + 1)
    rw [dotProduct_smul, dotProduct_sub, hv, huv]
    have he : u ⬝ᵥ v - 1 = -d := by dsimp [d]; ring
    rw [he]
    simp only [smul_eq_mul]
    field_simp
  have hnorm : (u - v) ⬝ᵥ (u - v) = 2 * d := by
    simp only [sub_dotProduct, dotProduct_sub, hu, hv, huv]
    dsimp [d]
    ring
  let R : ℝ := Real.sqrt 2 * (T + 1) / σ
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hxbound (z : G) : |x z| ≤ R := by
    have hw : (u z - v z) ^ 2 ≤ 2 * d := by
      have hh : (u - v) z * (u - v) z ≤ (u - v) ⬝ᵥ (u - v) :=
        Finset.single_le_sum (fun i _ => mul_self_nonneg ((u - v) i)) (Finset.mem_univ z)
      simpa only [Pi.sub_apply, ← pow_two, hnorm] using hh
    have hsq : (x z) ^ 2 ≤ R ^ 2 := by
      calc
        (x z) ^ 2 = (T + 1) ^ 2 * (u z - v z) ^ 2 / d ^ 2 := by
          simp only [x, mul_pow, div_pow]
          ring
        _ ≤ (T + 1) ^ 2 * (2 * d) / d ^ 2 := by gcongr
        _ = 2 * (T + 1) ^ 2 / d := by field_simp
        _ ≤ 2 * (T + 1) ^ 2 / σ ^ 2 := by gcongr
        _ = R ^ 2 := by
          dsimp [R]
          rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [abs_le]
    constructor <;> nlinarith
  obtain ⟨y, hey, hay, hy⟩ := exists_integer_halfspace_rounding u v x (-T) 1
    (by rw [hvx]; linarith) (by norm_num) (abs_coord_le_one_of_dot_self_eq_one hu)
  refine ⟨y, by rw [hux] at hay; linarith, hey, ?_⟩
  intro z
  have hxlo : -(H : ℝ) ≤ x z := by have := (abs_le.mp (hxbound z)).1; linarith
  have hxhi : x z ≤ (H : ℝ) := (abs_le.mp (hxbound z)).2.trans hH
  have hlo : -(H : ℤ) ≤ ⌊x z⌋ := Int.le_floor.mpr (by simpa using hxlo)
  have hhi : ⌈x z⌉ ≤ (H : ℤ) := Int.ceil_le.mpr (by simpa using hxhi)
  rw [abs_le]
  constructor
  · exact_mod_cast hlo.trans (hy z).1
  · exact_mod_cast (hy z).2.trans hhi

/-- One reference class keeps the zero offer; every other class takes its
favorite candidate, giving weak EF and a margin at the reference. -/
theorem exists_reference_integer_menu {I : Type*} [Fintype I]
    (u : I → G → ℝ) (j : I) (T σ : ℝ) (H : ℕ)
    (hu : ∀ i, u i ⬝ᵥ u i = 1) (hT : 0 ≤ T) (hσ : 0 < σ)
    (hsep : ∀ i k, i ≠ k → σ ^ 2 ≤ 1 - u i ⬝ᵥ u k)
    (hH : Real.sqrt 2 * (T + 1) / σ ≤ H) :
    ∃ b : I → G → ℤ, b j = 0 ∧
      (∀ i k, u i ⬝ᵥ (fun z => (b k z : ℝ)) ≤ u i ⬝ᵥ (fun z => (b i z : ℝ))) ∧
      (∀ i, i ≠ j →
        T ≤ u i ⬝ᵥ (fun z => (b i z : ℝ)) ∧
        u j ⬝ᵥ (fun z => (b i z : ℝ)) ≤ -T) ∧
      ∀ i z, |(b i z : ℝ)| ≤ H := by
  classical
  let J := {i : I // i ≠ j}
  have ho : ∀ i : J, ∃ y : G → ℤ,
      T ≤ u i ⬝ᵥ (fun z => (y z : ℝ)) ∧
      u j ⬝ᵥ (fun z => (y z : ℝ)) ≤ -T ∧ ∀ z, |(y z : ℝ)| ≤ H :=
    fun i => exists_integer_separator (u i) (u j) T σ H (hu i) (hu j) hT hσ
      (hsep i j i.2) hH
  choose y hy using ho
  have hm : ∀ i : J, ∃ q : J, ∀ p : J,
      u i ⬝ᵥ (fun z => (y p z : ℝ)) ≤ u i ⬝ᵥ (fun z => (y q z : ℝ)) := by
    intro i
    letI : Nonempty J := ⟨i⟩
    exact Finite.exists_max _
  choose best hbest using hm
  let b : I → G → ℤ := fun i => if hi : i = j then 0 else y (best ⟨i, hi⟩)
  have hb0 : b j = 0 := by simp [b]
  have hbi : ∀ i (hi : i ≠ j), b i = y (best ⟨i, hi⟩) := by intro i hi; simp [b, hi]
  refine ⟨b, hb0, ?_, ?_, ?_⟩
  · intro i k
    by_cases hi : i = j
    · subst i
      rw [hb0]
      by_cases hk : k = j
      · subst k; simp [hb0]
      · rw [hbi k hk]
        simpa using (hy (best ⟨k, hk⟩)).2.1.trans (neg_nonpos.mpr hT)
    · rw [hbi i hi]
      by_cases hk : k = j
      · subst k
        rw [hb0]
        have hown := (hy ⟨i, hi⟩).1.trans (hbest ⟨i, hi⟩ ⟨i, hi⟩)
        simpa using hT.trans hown
      · rw [hbi k hk]
        exact hbest ⟨i, hi⟩ (best ⟨k, hk⟩)
  · intro i hi
    rw [hbi i hi]
    exact ⟨(hy ⟨i, hi⟩).1.trans (hbest ⟨i, hi⟩ ⟨i, hi⟩),
      (hy (best ⟨i, hi⟩)).2.1⟩
  · intro i z
    by_cases hi : i = j
    · subst i
      simp only [hb0, Pi.zero_apply, Int.cast_zero, abs_zero]
      exact Nat.cast_nonneg _
    · rw [hbi i hi]
      exact (hy (best ⟨i, hi⟩)).2.2 z

theorem exists_positive_separating_menu {I : Type*} [Fintype I]
    (u : I → G → ℝ) (T σ : ℝ) (H : ℕ)
    (hu : ∀ i, u i ⬝ᵥ u i = 1) (hupos : ∀ i z, 0 ≤ u i z)
    (hT : 0 ≤ T) (hσ : 0 < σ)
    (hsep : ∀ i k, i ≠ k → σ ^ 2 ≤ 1 - u i ⬝ᵥ u k)
    (hH : Real.sqrt 2 * (T + 1) / σ ≤ H) :
    ∃ x : I → G → ℕ,
      (∀ i k, i ≠ k → 2 * T ≤ util (u i) (x i) - util (u i) (x k)) ∧
      (∀ i z, x i z ≤ 2 * Fintype.card I * H) ∧
      (∀ i z, 0 < x i z → 0 < u i z) := by
  classical
  have href := fun j => exists_reference_integer_menu u j T σ H hu hT hσ hsep hH
  choose b hb using href
  let s : I → G → ℤ := fun i z => ∑ j, b j i z
  let B : ℕ := Fintype.card I * H
  have hs (i k : I) : u i ⬝ᵥ (fun z => (s k z : ℝ)) =
      ∑ j, u i ⬝ᵥ (fun z => (b j k z : ℝ)) := by
    simp only [s, Int.cast_sum, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hsbound (i : I) (z : G) : |(s i z : ℝ)| ≤ B := by
    calc
      _ = |∑ j, (b j i z : ℝ)| := by simp [s]
      _ ≤ ∑ j, |(b j i z : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : I, (H : ℝ) := Finset.sum_le_sum fun j _ => (hb j).2.2.2 i z
      _ = _ := by simp [B]
  have hgap (i k : I) (hik : i ≠ k) :
      2 * T ≤ u i ⬝ᵥ (fun z => (s i z : ℝ)) - u i ⬝ᵥ (fun z => (s k z : ℝ)) := by
    rw [hs, hs, ← Finset.sum_sub_distrib]
    have htarg : (∑ j : I, if j = i then T else if j = k then T else 0) = 2 * T := by
      have he (j : I) : (if j = i then T else if j = k then T else 0) =
          (if j = i then T else 0) + (if j = k then T else 0) := by
        split_ifs <;> simp_all
      simp_rw [he]
      rw [Finset.sum_add_distrib]
      simp
      ring
    rw [← htarg]
    apply Finset.sum_le_sum
    intro j _
    by_cases hji : j = i
    · subst j
      simp only [ite_true]
      have h1 := ((hb i).2.2.1 k (Ne.symm hik)).2
      rw [(hb i).1]
      simpa [dotProduct] using neg_le_neg h1
    · by_cases hjk : j = k
      · subst j
        simp only [ite_eq_right hji, ite_true]
        have h1 := ((hb k).2.2.1 i hik).1
        rw [(hb k).1]
        simpa using h1
      · simp only [ite_eq_right hji, ite_eq_right hjk]
        exact sub_nonneg.mpr ((hb j).2.1 i k)
  have hnonneg (i : I) (z : G) : 0 ≤ s i z + (B : ℤ) := by
    have := (abs_le.mp (hsbound i z)).1
    exact_mod_cast (by linarith : (0 : ℝ) ≤ (s i z : ℝ) + B)
  let x : I → G → ℕ := fun i z => if u i z = 0 then 0 else (s i z + (B : ℤ)).toNat
  have hraw (i : I) (z : G) : ((s i z + (B : ℤ)).toNat : ℝ) = (s i z : ℝ) + B := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (hnonneg i z)]
    push_cast
    rfl
  have hxle (i : I) (z : G) : (x i z : ℝ) ≤ (s i z : ℝ) + B := by
    dsimp [x]
    split_ifs
    · exact_mod_cast hnonneg i z
    · exact (hraw i z).le
  have hown (i : I) : util (u i) (x i) = u i ⬝ᵥ (fun z => (s i z : ℝ) + B) := by
    apply Finset.sum_congr rfl
    intro z _
    dsimp [x]
    split_ifs with hz
    · simp [hz]
    · rw [hraw]
  have hother (i k : I) : util (u i) (x k) ≤ u i ⬝ᵥ (fun z => (s k z : ℝ) + B) := by
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hxle k z) (hupos i z)
  refine ⟨x, ?_, ?_, ?_⟩
  · intro i k hik
    rw [hown]
    have h1 := hgap i k hik
    have h2 := hother i k
    have hi : u i ⬝ᵥ (fun z => (s i z : ℝ) + B) =
        u i ⬝ᵥ (fun z => (s i z : ℝ)) + u i ⬝ᵥ (fun _ => (B : ℝ)) := dotProduct_add _ _ _
    have hk : u i ⬝ᵥ (fun z => (s k z : ℝ) + B) =
        u i ⬝ᵥ (fun z => (s k z : ℝ)) + u i ⬝ᵥ (fun _ => (B : ℝ)) := dotProduct_add _ _ _
    rw [hi] at *
    rw [hk] at h2
    linarith
  · intro i z
    have hbz := (abs_le.mp (hsbound i z)).2
    have h := hxle i z
    have : (x i z : ℝ) ≤ 2 * Fintype.card I * H := by dsimp [B] at *; push_cast at *; nlinarith
    exact_mod_cast this
  · intro i z hz
    have hne : u i z ≠ 0 := by
      intro h
      simp [x, h] at hz
    exact lt_of_le_of_ne (hupos i z) (Ne.symm hne)

end FairInventories
