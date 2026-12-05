import FairInventories.Rich

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G]

def Ignores (v : G → ℝ) (H : Set G) : Prop := ∀ z ∈ H, v z = 0

private theorem util_eq_zero_of_support {v : G → ℝ} {H : Set G}
    (h : Ignores v H) {x : G → ℕ} (hx : ∀ z ∉ H, x z = 0) : util v x = 0 := by
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : z ∈ H
  · simp [h z hz]
  · simp [hx z hz]

/-- Deep pure stocks can be divided equally among the other agents, with all
coordinate remainders assigned to one agent indifferent to the selected types. -/
theorem pureEF_of_ignores (v : A → G → ℝ) (hv : ∀ i z, 0 ≤ v i z) (H : Set G)
    (a : A) (ha : Ignores (v a) H) (hn : 2 ≤ Fintype.card A) :
    ∃ M : ℕ, ∀ k, (∀ z ∈ H, M ≤ k z) → (∀ z ∉ H, k z = 0) → FeasibleEF v k := by
  classical
  let p := Fintype.card A - 1
  have hp : 0 < p := by dsimp [p]; omega
  refine ⟨p * p, ?_⟩
  intro k hdeep hzero
  let q (z : G) := k z / p
  let r (z : G) := k z % p
  let x (i : A) := if i = a then r else q
  have hrq : r ≤ q := by
    intro z; by_cases hz : z ∈ H
    · exact (Nat.mod_lt _ hp).le.trans ((Nat.le_div_iff_mul_le hp).mpr (hdeep z hz))
    · simp [q, r, hzero z hz]
  have hu (i : A) : util (v a) (x i) = 0 := util_eq_zero_of_support ha (by
    intro z hz; by_cases hi : i = a <;> simp [x,q,r,hi,hzero z hz])
  refine ⟨x, ?_, ?_⟩
  · intro z
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
    have hs : (∑ i ∈ Finset.univ.erase a, x i z) = p * q z := by
      calc
        _ = ∑ _i ∈ Finset.univ.erase a, q z := by
          apply Finset.sum_congr rfl; intro i hi; simp [x, Finset.ne_of_mem_erase hi]
        _ = _ := by simp [p, Finset.card_erase_of_mem]
    rw [hs]; simpa [x, q, r, Nat.add_comm] using Nat.mod_add_div (k z) p
  · intro i j
    by_cases hi : i = a
    · subst i; simp [hu]
    · by_cases hj : j = a
      · simp only [x, ite_eq_left hj, ite_eq_right hi]
        exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hrq z)) (hv i z)
      · simp [x,hi,hj]

private theorem exists_cover (v : A → G → ℝ) (hv : ∀ i z, 0 ≤ v i z)
    (H : Set G) (z : G) (a : A)
    (h : ∀ i, i ≠ a → Ignores (v i) H → v i z = 0) :
    ∃ b : G → ℕ, (∀ j ∉ H, b j = 0) ∧ ∀ i, i ≠ a → v i z ≤ util (v i) b := by
  classical
  let base (j : G) : ℕ := if j ∈ H then 1 else 0
  have hvb (i : A) : 0 ≤ util (v i) base :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hv i j) (Nat.cast_nonneg _)
  have cover (i : A) : ∃ m : ℕ, i ≠ a → v i z ≤ (m : ℝ) * util (v i) base := by
    by_cases hi : i = a
    · exact ⟨0, fun ne => (ne hi).elim⟩
    by_cases hc : Ignores (v i) H
    · exact ⟨0, fun _ => by simp [h i hi hc]⟩
    have hp : 0 < util (v i) base := by
      unfold Ignores at hc
      push Not at hc
      obtain ⟨j,hj,hp⟩ := hc
      refine lt_of_lt_of_le (lt_of_le_of_ne (hv i j) (Ne.symm hp)) ?_
      have := Finset.single_le_sum (s := Finset.univ) (f := fun g => v i g * (base g : ℝ))
        (fun g _ => mul_nonneg (hv i g) (Nat.cast_nonneg _)) (Finset.mem_univ j)
      simpa [base, hj, util] using this
    obtain ⟨m,hm⟩ := exists_nat_ge (v i z / util (v i) base)
    exact ⟨m, fun _ => (div_le_iff₀ hp).mp hm⟩
  choose m hm using cover
  let M := ∑ i, m i
  refine ⟨fun j => M * base j, ?_, ?_⟩
  · intro j hj; simp [base,hj]
  · intro i hi
    calc v i z ≤ (m i : ℝ) * util (v i) base := hm i hi
         _ ≤ (M : ℝ) * util (v i) base := by
           apply mul_le_mul_of_nonneg_right _ (hvb i)
           exact_mod_cast Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
         _ = _ := by simp [util, Finset.mul_sum, mul_left_comm]

/-- The zero-projection branch of Theorem 2.1. -/
theorem sufficientEF_iff_zero_projection (v : A → G → ℝ) (hv : ∀ i z, 0 ≤ v i z)
    (H : Set G) (hZ : ∃ a, Ignores (v a) H) (hn : 2 ≤ Fintype.card A) :
    Sufficient (FeasibleEF v) H ↔
      ∀ z ∉ H, {i | Ignores (v i) H ∧ 0 < v i z}.Subsingleton := by
  classical
  obtain ⟨zero, hz0⟩ := hZ
  let : Nonempty A := ⟨zero⟩
  rw [sufficientEF_iff_single_items]
  constructor
  · rintro ⟨_, hsingle⟩ z hz
    obtain ⟨k, ⟨x, hx, he⟩, hk⟩ := hsingle z hz
    have total : (∑ i, x i z) = 1 := by simpa [hk z hz] using hx z
    have somePos : ∃ r, 0 < x r z := by
      by_contra! hall
      simp [fun i => Nat.eq_zero_of_le_zero (hall i)] at total
    obtain ⟨r, hr⟩ := somePos
    have owns (i : A) (h : Ignores (v i) H ∧ 0 < v i z) : 0 < x i z := by
      by_contra! hi
      have hu : util (v i) (x i) = 0 := by
        apply util_eq_zero_of_support h.1
        intro j hj
        by_cases hh : j = z
        · simpa [hh] using Nat.eq_zero_of_le_zero hi
        have hsum : (∑ b, x b j) = 0 := by simpa [hk j hj, hh] using hx j
        exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun b => x b j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hsum.le)
      have hp : 0 < util (v i) (x r) :=
        (mul_pos h.2 (by exact_mod_cast hr : 0 < (x r z : ℝ))).trans_le
          (Finset.single_le_sum (f := fun j => v i j * x r j)
            (fun j _ => mul_nonneg (hv i j) (Nat.cast_nonneg _)) (Finset.mem_univ z))
      linarith [he i r]
    intro i hi j hj
    by_contra hne
    have hs := Finset.single_le_sum (f := fun b => x b z) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩ : i ∈ Finset.univ.erase j)
    have ht := Finset.sum_erase_add Finset.univ (fun b => x b z) (Finset.mem_univ j)
    have hi' := owns i hi
    have hj' := owns j hj
    omega
  · intro h
    refine ⟨pureEF_of_ignores v hv H zero hz0 hn, ?_⟩
    intro z hz
    have recipient : ∃ a, Ignores (v a) H ∧ ∀ i, i ≠ a → Ignores (v i) H → v i z = 0 := by
      by_cases ex : ∃ a, Ignores (v a) H ∧ 0 < v a z
      · obtain ⟨a, ha⟩ := ex
        refine ⟨a, ha.1, ?_⟩
        intro i hi hiH
        by_contra hne
        exact hi (h z hz ⟨hiH,(hv i z).lt_of_ne (Ne.symm hne)⟩ ha)
      · exact ⟨zero, hz0, fun i _ hi => le_antisymm
          (not_lt.mp (fun hh => ex ⟨i, hi, hh⟩)) (hv i z)⟩
    obtain ⟨a, ha, had⟩ := recipient
    obtain ⟨b, hb, hu⟩ := exists_cover v hv H z a had
    let unit (j : G) : ℕ := if j = z then 1 else 0
    have hunit (i : A) : util (v i) unit = v i z := by simp [util,unit, mul_ite]
    let x (i : A) := if i = a then unit else b
    refine ⟨fun j => ∑ i, x i j, ⟨x, fun _ => rfl, ?_⟩, ?_⟩
    · intro i j
      by_cases hi : i = a
      · subst i; by_cases hj : j = a
        · simp [x,hj]
        · simpa [x,hj,hunit,util_eq_zero_of_support ha hb] using hv a z
      · by_cases hj : j = a
        · simpa [x,hi,hj,hunit] using hu i hi
        · simp [x,hi,hj]
    · intro j hj
      change (∑ i, x i j) = _
      rw [Finset.sum_eq_single a]
      · simp [x,unit]
      · intro i _ hi; simp [x,hi,hb j hj]
      · simp

end FairInventories
