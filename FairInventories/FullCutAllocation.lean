import FairInventories.FullTransfers

namespace FairInventories

namespace FullSupport

theorem util_single {G : Type*} [Fintype G] [DecidableEq G]
    (a : G → ℝ) (z : G) (q : ℕ) : util a (Pi.single z q) = a z * q := by
  simp [util, Pi.single_apply]

noncomputable def ordinaryCut {A G : Type*} [DecidableEq G]
    (a : A → G → ℝ) (c z : G) (q : ℕ) (l u : ℝ) : A → G → ℕ :=
  fun i => if u ≤ a i z then Pi.single z q else Pi.single c (cutCharge q l u)

theorem ordinaryCut_value {A G : Type*} [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c z : G) (q : ℕ) (l u : ℝ) (hc : ∀ i, a i c = 1) (i j : A) :
    util (a i) (ordinaryCut a c z q l u j) =
      if u ≤ a j z then a i z * q else cutCharge q l u := by
  unfold ordinaryCut
  split_ifs <;> simp [util_single, hc]

theorem ordinaryCut_advantage {A G : Type*} [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c z : G) (q : ℕ) {l u : ℝ}
    (hl : 0 ≤ l) (hlu : l < u) (hc : ∀ i, a i c = 1) (i j : A)
    (hopp : (u ≤ a i z ∧ a j z ≤ l) ∨ (a i z ≤ l ∧ u ≤ a j z)) :
    (q : ℝ) * |a i z - (l + u) / 2| - 1 <
      util (a i) (ordinaryCut a c z q l u i) -
        util (a i) (ordinaryCut a c z q l u j) := by
  rw [ordinaryCut_value a c z q l u hc i i, ordinaryCut_value a c z q l u hc i j]
  obtain ⟨hi, hj⟩ | ⟨hi, hj⟩ := hopp
  · have hj' : ¬u ≤ a j z := by linarith
    have hsign : 0 ≤ a i z - (l + u) / 2 := by linarith
    rw [ite_eq_left hi, ite_eq_right hj', abs_of_nonneg hsign]
    have h := cut_high_advantage (q := q) (a := a i z) hl hlu.le
    nlinarith
  · have hi' : ¬u ≤ a i z := by linarith
    have hsign : a i z - (l + u) / 2 ≤ 0 := by linarith
    rw [ite_eq_right hi', ite_eq_left hj, abs_of_nonpos hsign]
    have h := cut_low_advantage (q := q) (a := a i z) (l := l) (u := u)
    nlinarith

theorem ordinaryCut_ef {A G : Type*} [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c z : G) {t : ℕ} {m l u : ℝ}
    (ht : 1 ≤ t) (hm : 0 < m) (hl : 0 ≤ l) (hlu : l < u)
    (hc : ∀ i, a i c = 1) (hbetween : ∀ i, a i z ≤ l ∨ u ≤ a i z) :
    EF a (ordinaryCut a c z (cutCopies t m (u - l)) l u) := by
  intro i j
  by_cases hi : u ≤ a i z <;> by_cases hj : u ≤ a j z
  · simp only [ordinaryCut, hi, hj, reduceIte]
    exact le_rfl
  · have hjlow : a j z ≤ l := (hbetween j).resolve_right hj
    have hadv := ordinaryCut_advantage a c z (cutCopies t m (u - l)) hl hlu hc i j (Or.inl ⟨hi, hjlow⟩)
    have hdist : (u - l) / 2 ≤ |a i z - (l + u) / 2| := by
      rw [abs_of_nonneg (by linarith : 0 ≤ a i z - (l + u) / 2)]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg (cutCopies t m (u - l)) :
      (0 : ℝ) ≤ cutCopies t m (u - l))
    have hδ := delta_pos ht hm
    have hmargin := small_gap_margin (e := 0) ht hm (sub_pos.mpr hlu) (by linarith)
    have hA := separation_pos ht hm
    nlinarith
  · have hilow : a i z ≤ l := (hbetween i).resolve_right hi
    have hadv := ordinaryCut_advantage a c z (cutCopies t m (u - l)) hl hlu hc i j (Or.inr ⟨hilow, hj⟩)
    have hdist : (u - l) / 2 ≤ |a i z - (l + u) / 2| := by
      rw [abs_of_nonpos (by linarith : a i z - (l + u) / 2 ≤ 0)]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg (cutCopies t m (u - l)) :
      (0 : ℝ) ≤ cutCopies t m (u - l))
    have hδ := delta_pos ht hm
    have hmargin := small_gap_margin (e := 0) ht hm (sub_pos.mpr hlu) (by linarith)
    have hA := separation_pos ht hm
    nlinarith
  · simp only [ordinaryCut, hi, hj, reduceIte]
    exact le_rfl

theorem ordinaryCut_stock {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (c z : G) (q : ℕ) (l u : ℝ) (hcz : c ≠ z) :
    (∑ i, ordinaryCut a c z q l u i z) =
      (Finset.univ.filter fun i => u ≤ a i z).card * q ∧
    (∑ i, ordinaryCut a c z q l u i c) =
      (Finset.univ.filter fun i => ¬u ≤ a i z).card * cutCharge q l u := by
  classical
  have hz (i : A) : ordinaryCut a c z q l u i z = if u ≤ a i z then q else 0 := by
    unfold ordinaryCut
    split_ifs <;> simp [Ne.symm hcz]
  have hcoin (i : A) : ordinaryCut a c z q l u i c =
      if u ≤ a i z then 0 else cutCharge q l u := by
    unfold ordinaryCut
    split_ifs <;> simp [hcz]
  constructor
  · simp_rw [hz]
    simp [Finset.sum_ite]
  · simp_rw [hcoin]
    simp [Finset.sum_ite]

noncomputable def zeroCut {A G : Type*} [DecidableEq G]
    (a : A → G → ℝ) (c z : G) (n J : ℕ) (u : ℝ) : A → G → ℕ :=
  fun i => if a i z = 0 then Pi.single c J else Pi.single z (n + ⌈2 * (J : ℝ) / u⌉₊)

theorem zeroCut_value {A G : Type*} [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c z : G) (n J : ℕ) (u : ℝ) (hc : ∀ i, a i c = 1) (i j : A) :
    util (a i) (zeroCut a c z n J u j) =
      if a j z = 0 then (J : ℝ) else a i z * (n + ⌈2 * (J : ℝ) / u⌉₊) := by
  unfold zeroCut
  split_ifs <;> simp [util_single, hc]

theorem zeroCut_positive_margin {A G : Type*} [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c z : G) (n J : ℕ) {u : ℝ} (hu : 0 < u)
    (hc : ∀ i, a i c = 1) (i j : A) (hi : u ≤ a i z) (hj : a j z = 0) :
    (J : ℝ) + n * a i z ≤
      util (a i) (zeroCut a c z n J u i) - util (a i) (zeroCut a c z n J u j) := by
  have hiz : a i z ≠ 0 := ne_of_gt (hu.trans_le hi)
  rw [zeroCut_value a c z n J u hc i i, zeroCut_value a c z n J u hc i j]
  simp only [hiz, hj, reduceIte]
  have h := zero_cut_positive_advantage (n := n) (J := J) hu hi
  push_cast at h
  nlinarith

theorem zeroCut_zero_margin {A G : Type*} [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c z : G) (n J : ℕ) (u : ℝ) (hc : ∀ i, a i c = 1)
    (i j : A) (hi : a i z = 0) (hj : a j z ≠ 0) :
    util (a i) (zeroCut a c z n J u i) - util (a i) (zeroCut a c z n J u j) = J := by
  rw [zeroCut_value a c z n J u hc i i, zeroCut_value a c z n J u hc i j]
  simp [hi, hj]

theorem zeroCut_ef {A G : Type*} [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c z : G) (n J : ℕ) {u : ℝ} (hu : 0 < u)
    (hc : ∀ i, a i c = 1) (hpositive : ∀ i, a i z ≠ 0 → u ≤ a i z) :
    EF a (zeroCut a c z n J u) := by
  intro i j
  by_cases hi : a i z = 0 <;> by_cases hj : a j z = 0
  · simp only [zeroCut, hi, hj, reduceIte]
    exact le_rfl
  · have h := zeroCut_zero_margin a c z n J u hc i j hi hj
    have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    linarith
  · have h := zeroCut_positive_margin a c z n J hu hc i j (hpositive i hi) hj
    have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have hval : 0 ≤ (n : ℝ) * a i z := mul_nonneg (Nat.cast_nonneg _) (hu.trans_le (hpositive i hi)).le
    linarith
  · simp only [zeroCut, hi, hj, reduceIte]
    exact le_rfl

end FullSupport

end FairInventories
