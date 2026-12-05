import FairInventories.Basic

namespace FairInventories

variable {A : Type*} [Fintype A]

theorem mixed_sum_update {R : Type*} [AddCommGroup R] [DecidableEq A]
    (f : A → R) (a : A) (r : R) :
    (∑ i, Function.update f a r i) = (∑ i, f i) - f a + r := by
  have he : Function.update f a r = f + Pi.single a (r - f a) := by
    ext i
    by_cases hi : i = a
    · subst i; simp
    · simp [hi]
  rw [he]
  simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true]
  abel

theorem mixed_quadratic_update [DecidableEq A] (U : A → ℝ) (h : ℝ)
    (e : A → ℤ) (a : A) (r : ℤ) :
    (∑ i, (U i + h * (Function.update e a r i : ℝ)) ^ 2) =
      (∑ i, (U i + h * (e i : ℝ)) ^ 2) - (U a + h * e a) ^ 2 + (U a + h * r) ^ 2 := by
  have he : (fun i => (U i + h * (Function.update e a r i : ℝ)) ^ 2) =
      Function.update (fun i => (U i + h * (e i : ℝ)) ^ 2) a ((U a + h * r) ^ 2) := by
    ext i
    by_cases hi : i = a <;> simp [hi]
  rw [he, mixed_sum_update]

/-- The class reserve can be distributed completely, at most twice its per-agent
size to one person, while reducing the utility spread from one to one cheapest item. -/
theorem exists_cheapest_reserve (U : A → ℝ) (h : ℝ) (B : ℕ)
    (hh : 0 < h) (hB : 1 ≤ B) (hfloor : 1 < ((B : ℝ) + 1) * h)
    (hspread : ∀ i j, U j - U i ≤ 1) :
    ∃ e : A → ℕ, (∑ i, e i) = Fintype.card A * B ∧
      (∀ i, e i ≤ 2 * B) ∧
      ∀ i j, (U j + h * e j) - (U i + h * e i) ≤ h := by
  classical
  let N : ℕ := Fintype.card A * B
  let S : Set (A → ℤ) := {e | (∀ i, 0 ≤ e i) ∧ (∑ i, e i) = N}
  have hf : S.Finite := by
    refine (Set.finite_Icc (0 : A → ℤ) (fun _ => (N : ℤ))).subset ?_
    intro e he
    refine ⟨he.1, ?_⟩
    intro i
    have hs : e i ≤ ∑ j, e j :=
      Finset.single_le_sum (fun j _ => he.1 j) (Finset.mem_univ i)
    simpa [he.2] using hs
  have hn : hf.toFinset.Nonempty := by
    refine ⟨fun _ => (B : ℤ), hf.mem_toFinset.mpr ?_⟩
    refine ⟨fun _ => Int.natCast_nonneg _, ?_⟩
    simp [N]
  let W : (A → ℤ) → ℝ := fun e => ∑ i, (U i + h * e i) ^ 2
  obtain ⟨e, he, hmin⟩ := Finset.exists_min_image hf.toFinset W hn
  obtain ⟨he0, hesum⟩ := hf.mem_toFinset.mp he
  have hstationary : ∀ i j, 0 < e j → U j + h * e j ≤ U i + h * e i + h := by
    intro i j hej
    by_contra! hgap
    have hij : i ≠ j := by intro heq; subst j; linarith
    let f : A → ℤ := Function.update (Function.update e j (e j - 1)) i (e i + 1)
    have hfS : f ∈ S := by
      constructor
      · intro a
        by_cases hai : a = i
        · subst a; simp [f]; linarith [he0 i]
        · by_cases haj : a = j
          · subst a; simp [f, hai]; omega
          · simpa [f, hai, haj] using he0 a
      · simp only [f, mixed_sum_update, Function.update_of_ne hij]
        omega
    have hcost : W f - W e = -2 * h *
        ((U j + h * e j) - (U i + h * e i) - h) := by
      dsimp [W, f]
      rw [mixed_quadratic_update, mixed_quadratic_update]
      simp only [Function.update_of_ne hij, Int.cast_add, Int.cast_sub, Int.cast_one]
      ring
    have hnegative : W f < W e := by
      have hp := mul_pos hh (show 0 < (U j + h * e j) - (U i + h * e i) - h by linarith)
      linarith
    exact hnegative.not_ge (hmin f (hf.mem_toFinset.mpr hfS))
  have hbalanced : ∀ i j, (U j + h * e j) - (U i + h * e i) ≤ h := by
    intro i j
    by_contra! hgap
    have hej : e j = 0 := by
      by_contra hne
      have hp : 0 < e j := lt_of_le_of_ne (he0 j) (Ne.symm hne)
      have hs := hstationary i j hp
      linarith
    have heB : ∀ a, e a ≤ (B : ℤ) := by
      intro a
      by_contra! hlarge
      have hlarge' : ((B : ℝ) + 1) ≤ (e a : ℝ) := by exact_mod_cast hlarge
      have hpa : 0 < e a := by have : (0 : ℤ) ≤ B := Int.natCast_nonneg _; omega
      have hsa := hstationary i a hpa
      have hspr := hspread a j
      have hmul := mul_le_mul_of_nonneg_right hlarge' hh.le
      simp only [hej, Int.cast_zero, mul_zero, add_zero] at hgap
      nlinarith
    have hstrict : (∑ a, e a) < ∑ _a : A, (B : ℤ) := by
      apply Finset.sum_lt_sum (fun a _ => heB a)
      refine ⟨j, Finset.mem_univ j, ?_⟩
      have hB' : (0 : ℤ) < B := by exact_mod_cast hB
      simpa [hej] using hB'
    have : (∑ _a : A, (B : ℤ)) = N := by simp [N]
    rw [this, hesum] at hstrict
    exact hstrict.false
  have hemax : ∀ j, e j ≤ 2 * (B : ℤ) := by
    intro j
    by_contra! hlarge
    have hsmall : ∃ i, e i < (B : ℤ) := by
      by_contra! hno
      have hstrict : (∑ _i : A, (B : ℤ)) < ∑ i, e i := by
        apply Finset.sum_lt_sum (fun i _ => hno i)
        refine ⟨j, Finset.mem_univ j, ?_⟩
        have : (0 : ℤ) ≤ B := Int.natCast_nonneg _
        omega
      have : (∑ _i : A, (B : ℤ)) = N := by simp [N]
      rw [this, hesum] at hstrict
      exact hstrict.false
    obtain ⟨i, hi⟩ := hsmall
    have hi' : (e i : ℝ) ≤ (B : ℝ) - 1 := by
      have hii : e i + 1 ≤ (B : ℤ) := by omega
      have hii' : (e i : ℝ) + 1 ≤ B := by exact_mod_cast hii
      linarith
    have hj' : 2 * (B : ℝ) + 1 ≤ (e j : ℝ) := by exact_mod_cast hlarge
    have hs := hbalanced i j
    have hspr := hspread j i
    have hmi := mul_le_mul_of_nonneg_left hi' hh.le
    have hmj := mul_le_mul_of_nonneg_left hj' hh.le
    nlinarith
  refine ⟨fun i => (e i).toNat, ?_, ?_, ?_⟩
  · apply Int.ofNat_inj.mp
    push_cast
    simp_rw [Int.toNat_of_nonneg (he0 _)]
    exact hesum
  · intro i
    have hbound := hemax i
    simpa using Int.toNat_le_toNat hbound
  · intro i j
    have hi : ((e i).toNat : ℝ) = (e i : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (he0 i)]
    have hj : ((e j).toNat : ℝ) = (e j : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (he0 j)]
    rw [hi, hj]
    exact hbalanced i j

theorem exists_floor_cheapest_reserve (U : A → ℝ) (h : ℝ)
    (hh : 0 < h) (hh1 : h ≤ 1) (hspread : ∀ i j, U j - U i ≤ 1) :
    ∃ e : A → ℕ, (∑ i, e i) = Fintype.card A * ⌊1 / h⌋₊ ∧
      (∀ i, e i ≤ 2 * ⌊1 / h⌋₊) ∧
      ∀ i j, (U j + h * e j) - (U i + h * e i) ≤ h := by
  apply exists_cheapest_reserve U h ⌊1 / h⌋₊ hh
  · exact (Nat.one_le_floor_iff _).2 ((le_div_iff₀ hh).2 (by simpa))
  · have hc := Nat.lt_floor_add_one (1 / h)
    exact (div_lt_iff₀ hh).mp hc
  · exact hspread

end FairInventories
