import FairInventories.Basic

namespace FairInventories

namespace FullSupport

theorem exists_lowest_subfinset {A : Type*} [DecidableEq A]
    (B : Finset A) (f : A → ℝ) {r : ℕ} (hr : r ≤ B.card) :
    ∃ S ⊆ B, S.card = r ∧ ∀ i ∈ S, ∀ j ∈ B, j ∉ S → f i ≤ f j := by
  classical
  let family := B.powerset.filter (fun S : Finset A => S.card = r)
  have hfamily : family.Nonempty := by
    obtain ⟨S, hSB, hS⟩ := Finset.exists_subset_card_eq hr
    exact ⟨S, by simp [family, hSB, hS]⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image family (fun S => ∑ i ∈ S, f i) hfamily
  obtain ⟨hSB, hcard⟩ : S ⊆ B ∧ S.card = r := by simpa [family] using hS
  refine ⟨S, hSB, hcard, ?_⟩
  intro i hi j hjB hj
  let T := insert j (S.erase i)
  have hj' : j ∉ S.erase i := fun h => hj (Finset.mem_of_mem_erase h)
  have hTcard : T.card = r := by
    dsimp [T]
    rw [Finset.card_insert_of_notMem hj', Finset.card_erase_of_mem hi]
    have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  have hTB : T ⊆ B := by
    intro a ha
    obtain rfl | ha := Finset.mem_insert.mp ha
    · exact hjB
    · exact hSB (Finset.mem_of_mem_erase ha)
  have hT : T ∈ family := by simp [family, hTB, hTcard]
  have hle := hmin T hT
  have hsumT : (∑ a ∈ T, f a) = f j + ∑ a ∈ S.erase i, f a := by
    exact Finset.sum_insert hj'
  have hsumS := Finset.sum_erase_add S f hi
  linarith

theorem exists_lowest_subset {A : Type*} [Fintype A]
    (f : A → ℝ) {r : ℕ} (hr : r ≤ Fintype.card A) :
    ∃ S : Finset A, S.card = r ∧ ∀ i ∈ S, ∀ j ∉ S, f i ≤ f j := by
  classical
  obtain ⟨S, _, hcard, hS⟩ := exists_lowest_subfinset Finset.univ f
    (by simpa only [Finset.card_univ] using hr)
  exact ⟨S, hcard, fun i hi j hj => hS i hi j (Finset.mem_univ _) hj⟩

theorem balanced_rounding {A : Type*} [Fintype A] [Nonempty A]
    (α : A → ℝ) (M : ℤ) :
    ∃ q : A → ℤ, (∑ i, q i) = M ∧
      ∀ i j, (q i : ℝ) + α i ≤ (q j : ℝ) + α j + 1 := by
  classical
  let p (i : A) : ℤ := -⌊α i⌋
  let n : ℤ := Fintype.card A
  let z : ℤ := M - ∑ i, p i
  let k : ℤ := z / n
  let r : ℤ := z % n
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hr0 : 0 ≤ r := Int.emod_nonneg z (ne_of_gt hn)
  have hrlt : r < n := Int.emod_lt_of_pos z hn
  have hrcast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
  have hr : r.toNat ≤ Fintype.card A := by
    have hle : (r.toNat : ℤ) ≤ (Fintype.card A : ℤ) := by
      rw [hrcast]
      exact hrlt.le
    exact_mod_cast hle
  let f (i : A) : ℝ := (p i : ℝ) + α i
  have hf (i : A) : 0 ≤ f i ∧ f i < 1 := by
    have hfl := Int.floor_le (α i)
    have hfu := Int.lt_floor_add_one (α i)
    dsimp [f, p]
    push_cast
    constructor <;> linarith
  obtain ⟨S, hScard, hS⟩ := exists_lowest_subset f hr
  let q (i : A) : ℤ := p i + k + if i ∈ S then 1 else 0
  have hsumq : (∑ i, q i) = M := by
    have hSsum : (∑ i : A, if i ∈ S then (1 : ℤ) else 0) = S.card := by simp
    have hdiv : n * k + r = z := Int.mul_ediv_add_emod z n
    have hScast : (S.card : ℤ) = r := by rw [hScard, hrcast]
    dsimp [q]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hSsum]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (∑ i, p i) + n * k + S.card = M
    rw [hScast]
    dsimp [z] at hdiv
    linarith
  refine ⟨q, hsumq, ?_⟩
  intro i j
  have hfi := hf i
  have hfj := hf j
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · dsimp [q]
    simp only [hi, hj, reduceIte, Int.cast_add, Int.cast_one]
    dsimp [f] at hfi hfj
    linarith
  · have hlow := hS i hi j hj
    dsimp [q]
    simp only [hi, hj, reduceIte, Int.cast_add, Int.cast_one, Int.cast_zero]
    dsimp [f] at hlow
    linarith
  · dsimp [q]
    simp only [hi, hj, reduceIte, Int.cast_add, Int.cast_one, Int.cast_zero]
    dsimp [f] at hfi hfj
    linarith
  · dsimp [q]
    simp only [hi, hj, reduceIte, Int.cast_add, Int.cast_zero]
    dsimp [f] at hfi hfj
    linarith

theorem rounded_score_mean_bounds {A : Type*} [Fintype A] [Nonempty A]
    (α : A → ℝ) (q : A → ℤ) (H : ℤ)
    (hq : ∑ i, q i = Fintype.card A * H)
    (hscore : ∀ i j, (q i : ℝ) + α i ≤ (q j : ℝ) + α j + 1) (i : A) :
    (q i : ℝ) + α i - 1 ≤ (H : ℝ) + (∑ j, α j) / Fintype.card A ∧
      (H : ℝ) + (∑ j, α j) / Fintype.card A ≤ (q i : ℝ) + α i + 1 := by
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hq' : (∑ i, (q i : ℝ)) = Fintype.card A * (H : ℝ) := by exact_mod_cast hq
  have hsum : (∑ j, ((q j : ℝ) + α j)) = Fintype.card A * (H : ℝ) + ∑ j, α j := by
    rw [Finset.sum_add_distrib, hq']
  have hupper : (∑ j, ((q j : ℝ) + α j)) ≤
      Fintype.card A * ((q i : ℝ) + α i + 1) := by
    calc
      _ ≤ ∑ _j : A, ((q i : ℝ) + α i + 1) :=
        Finset.sum_le_sum fun j _ => hscore j i
      _ = _ := by simp [mul_add]
  have hlower : Fintype.card A * ((q i : ℝ) + α i) ≤
      (∑ j, ((q j : ℝ) + α j)) + Fintype.card A := by
    calc
      _ = ∑ _j : A, ((q i : ℝ) + α i) := by simp [mul_add]
      _ ≤ ∑ j, ((q j : ℝ) + α j + 1) :=
        Finset.sum_le_sum fun j _ => hscore i j
      _ = _ := by simp [Finset.sum_add_distrib]
  have hmean : (H : ℝ) + (∑ j, α j) / Fintype.card A =
      (Fintype.card A * (H : ℝ) + ∑ j, α j) / Fintype.card A := by
    field_simp
  rw [hmean]
  constructor
  · apply (le_div_iff₀ hn).2
    rw [hsum] at hlower
    nlinarith
  · apply (div_le_iff₀ hn).2
    rw [hsum] at hupper
    nlinarith

theorem rounded_payment_bound {A : Type*} [Fintype A] [Nonempty A]
    (α : A → ℝ) (q : A → ℤ) (H : ℤ) {U : ℝ}
    (hq : ∑ i, q i = Fintype.card A * H)
    (hscore : ∀ i j, (q i : ℝ) + α i ≤ (q j : ℝ) + α j + 1)
    (hα : ∀ i, 0 ≤ α i ∧ α i ≤ U) (i : A) :
    |(q i : ℝ) - H| ≤ U + 1 := by
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hmean0 : 0 ≤ (∑ j, α j) / Fintype.card A :=
    div_nonneg (Finset.sum_nonneg fun j _ => (hα j).1) hn.le
  have hmeanU : (∑ j, α j) / Fintype.card A ≤ U := by
    apply (div_le_iff₀ hn).2
    calc
      _ ≤ ∑ _j : A, U := Finset.sum_le_sum fun j _ => (hα j).2
      _ = _ := by simp [mul_comm]
  obtain ⟨hlo, hhi⟩ := rounded_score_mean_bounds α q H hq hscore i
  apply abs_le.mpr
  constructor <;> linarith [(hα i).1, (hα i).2]

theorem balanced_rounding_nonneg {A : Type*} [Fintype A] [Nonempty A]
    (α : A → ℝ) (M : ℕ) {U : ℝ} (hα : ∀ i, 0 ≤ α i ∧ α i ≤ U)
    (hM : (Fintype.card A : ℝ) * (U + 1) ≤ M) :
    ∃ q : A → ℕ, (∑ i, q i) = M ∧
      ∀ i j, (q i : ℝ) + α i ≤ (q j : ℝ) + α j + 1 := by
  obtain ⟨q, hq, hscore⟩ := balanced_rounding α M
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hq' : (∑ i, (q i : ℝ)) = M := by exact_mod_cast hq
  have hnonneg (i : A) : 0 ≤ q i := by
    have hsum : (∑ j, (q j : ℝ)) ≤ Fintype.card A * ((q i : ℝ) + U + 1) := by
      calc
        _ ≤ ∑ _j : A, ((q i : ℝ) + U + 1) := by
          apply Finset.sum_le_sum
          intro j _
          linarith [hscore j i, (hα j).1, (hα i).2]
        _ = _ := by simp [mul_add]
    have hqi : (0 : ℝ) ≤ q i := by
      rw [hq'] at hsum
      nlinarith
    exact_mod_cast hqi
  refine ⟨fun i => (q i).toNat, ?_, ?_⟩
  · apply Int.ofNat_inj.mp
    push_cast
    simpa only [Int.toNat_of_nonneg (hnonneg _)] using hq
  · intro i j
    have hi : ((q i).toNat : ℝ) = q i := by exact_mod_cast Int.toNat_of_nonneg (hnonneg i)
    have hj : ((q j).toNat : ℝ) = q j := by exact_mod_cast Int.toNat_of_nonneg (hnonneg j)
    simpa only [hi, hj] using hscore i j

end FullSupport

end FairInventories
