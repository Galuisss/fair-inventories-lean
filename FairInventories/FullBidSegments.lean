import FairInventories.FullGridShift

namespace FairInventories

namespace FullSupport

theorem first_adjacent_change {L : Type*} {r : ℕ} (f : Fin r → L) (i j : Fin r)
    (hij : i < j) (hchange : f i ≠ f j) :
    ∃ k : Fin (r - 1), i.val ≤ k.val ∧ k.val < j.val ∧
      f ⟨k.val, by omega⟩ = f i ∧ f ⟨k.val + 1, by omega⟩ ≠ f i := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < r,
      i.val < k ∧ k ≤ j.val ∧ f ⟨k, hk⟩ ≠ f i :=
    ⟨j.val, j.isLt, hij, le_rfl, Ne.symm hchange⟩
  let k := Nat.find hex
  obtain ⟨hkr, hik, hkj, hfk⟩ := Nat.find_spec hex
  change k < r at hkr
  change i.val < k at hik
  change k ≤ j.val at hkj
  change f ⟨k, hkr⟩ ≠ f i at hfk
  have hkpos : 0 < k := by omega
  have hkm : k - 1 < r := by omega
  have hprev : f ⟨k - 1, hkm⟩ = f i := by
    by_contra hprev
    have hi_prev : i.val < k - 1 := by
      by_contra hle
      have heq : (⟨k - 1, hkm⟩ : Fin r) = i := by
        apply Fin.ext
        change k - 1 = i.val
        omega
      exact hprev (congrArg f heq)
    have hpre : ∃ hk : k - 1 < r,
        i.val < k - 1 ∧ k - 1 ≤ j.val ∧ f ⟨k - 1, hk⟩ ≠ f i :=
      ⟨hkm, hi_prev, by omega, hprev⟩
    have hmin := Nat.find_min' hex hpre
    change k ≤ k - 1 at hmin
    omega
  let gap : Fin (r - 1) := ⟨k - 1, by omega⟩
  have hsucc : (⟨gap.val + 1, by omega⟩ : Fin r) = ⟨k, hkr⟩ := Fin.ext (by dsimp [gap]; omega)
  refine ⟨gap, by dsimp [gap]; omega, by dsimp [gap]; omega, ?_, ?_⟩
  · exact hprev
  · rw [hsucc]
    exact hfk

theorem last_adjacent_change {L : Type*} {r : ℕ} (f : Fin r → L) (i j : Fin r)
    (hij : i < j) (hchange : f i ≠ f j) :
    ∃ k : Fin (r - 1), i.val ≤ k.val ∧ k.val < j.val ∧
      f ⟨k.val, by omega⟩ ≠ f j ∧ f ⟨k.val + 1, by omega⟩ = f j := by
  classical
  let candidates := Finset.univ.filter fun k : Fin r => i ≤ k ∧ k < j ∧ f k ≠ f j
  have hnonempty : candidates.Nonempty := ⟨i, by simp [candidates, hij, hchange]⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image candidates Fin.val hnonempty
  obtain ⟨hik, hkj, hfk⟩ : i ≤ k ∧ k < j ∧ f k ≠ f j := (Finset.mem_filter.mp hk).2
  have hkj' : k.val < j.val := hkj
  have hk1 : k.val + 1 < r := by omega
  have hnext : f ⟨k.val + 1, hk1⟩ = f j := by
    by_contra hnext
    have hnextj : (⟨k.val + 1, hk1⟩ : Fin r) < j := by
      by_contra hle
      change ¬(k.val + 1 < j.val) at hle
      have heq : (⟨k.val + 1, hk1⟩ : Fin r) = j := by
        apply Fin.ext
        change k.val + 1 = j.val
        omega
      exact hnext (congrArg f heq)
    have hmem : (⟨k.val + 1, hk1⟩ : Fin r) ∈ candidates := by
      simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by change i.val ≤ k.val + 1; omega, hnextj, hnext⟩
    have hbad := hmax _ hmem
    change k.val + 1 ≤ k.val at hbad
    omega
  refine ⟨⟨k.val, by omega⟩, hik, hkj, ?_, hnext⟩
  exact hfk

noncomputable def adjacentLower {r : ℕ} (b : Fin r ↪o ℝ) (d : Fin (r - 1)) : ℝ :=
  b ⟨d.val, by omega⟩

noncomputable def adjacentUpper {r : ℕ} (b : Fin r ↪o ℝ) (d : Fin (r - 1)) : ℝ :=
  b ⟨d.val + 1, by omega⟩

theorem separating_adjacent_gap {r : ℕ} (b : Fin r ↪o ℝ) {δ θ : ℝ}
    (hδ : 0 < δ) (i j : Fin r)
    (hchange : shiftedLabel δ θ (b i) ≠ shiftedLabel δ θ (b j)) :
    ∃ d : Fin (r - 1),
      shiftedLabel δ θ (adjacentLower b d) ≠ shiftedLabel δ θ (adjacentUpper b d) ∧
      (adjacentUpper b d - adjacentLower b d) / 2 ≤
        |b i - (adjacentLower b d + adjacentUpper b d) / 2| ∧
      (|b i - b j| - δ) / 2 ≤ |b i - (adjacentLower b d + adjacentUpper b d) / 2| ∧
      ((b i ≤ adjacentLower b d ∧ adjacentUpper b d ≤ b j) ∨
        (b j ≤ adjacentLower b d ∧ adjacentUpper b d ≤ b i)) := by
  classical
  let f (a : Fin r) := shiftedLabel δ θ (b a)
  rcases lt_trichotomy i j with hij | hij | hji
  · obtain ⟨d, hid, hdj, hdl, hdu⟩ := last_adjacent_change f i j hij hchange
    have hlow : b i ≤ adjacentLower b d := b.monotone hid
    have hupp : adjacentUpper b d ≤ b j := b.monotone (by change d.val + 1 ≤ j.val; omega)
    have hgap : adjacentLower b d < adjacentUpper b d := b.strictMono (by change d.val < d.val + 1; omega)
    have hdiam : |adjacentUpper b d - b j| < δ := same_label_diameter hδ hdu
    have hbij : b i < b j := b.strictMono hij
    have hsign : b i - (adjacentLower b d + adjacentUpper b d) / 2 ≤ 0 := by linarith
    have hcut : shiftedLabel δ θ (adjacentLower b d) ≠ shiftedLabel δ θ (adjacentUpper b d) := by
      rw [show shiftedLabel δ θ (adjacentUpper b d) = shiftedLabel δ θ (b j) from hdu]
      exact hdl
    refine ⟨d, hcut, ?_, ?_, Or.inl ⟨hlow, hupp⟩⟩
    · rw [abs_of_nonpos hsign]
      linarith
    · rw [abs_of_nonpos hsign, abs_of_neg (by linarith : b i - b j < 0)]
      linarith [(abs_lt.mp hdiam).1]
  · exact (hchange (congrArg (shiftedLabel δ θ ∘ b) hij)).elim
  · obtain ⟨d, hjd, hdi, hdl, hdu⟩ := first_adjacent_change f j i hji (Ne.symm hchange)
    have hlow : b j ≤ adjacentLower b d := b.monotone hjd
    have hupp : adjacentUpper b d ≤ b i := b.monotone (by change d.val + 1 ≤ i.val; omega)
    have hgap : adjacentLower b d < adjacentUpper b d := b.strictMono (by change d.val < d.val + 1; omega)
    have hdiam : |adjacentLower b d - b j| < δ := same_label_diameter hδ hdl
    have hbij : b j < b i := b.strictMono hji
    have hsign : 0 ≤ b i - (adjacentLower b d + adjacentUpper b d) / 2 := by linarith
    have hcut : shiftedLabel δ θ (adjacentLower b d) ≠ shiftedLabel δ θ (adjacentUpper b d) := by
      rw [show shiftedLabel δ θ (adjacentLower b d) = shiftedLabel δ θ (b j) from hdl]
      exact Ne.symm hdu
    refine ⟨d, hcut, ?_, ?_, Or.inr ⟨hlow, hupp⟩⟩
    · rw [abs_of_nonneg hsign]
      linarith
    · rw [abs_of_nonneg hsign, abs_of_pos (by linarith : 0 < b i - b j)]
      linarith [(abs_lt.mp hdiam).2]

noncomputable def positiveBids {A : Type*} [Fintype A] (a : A → ℝ) : Finset ℝ :=
  (Finset.univ.image a).filter (fun b => 0 < b)

noncomputable def orderedBid {A : Type*} [Fintype A] (a : A → ℝ) :
    Fin (positiveBids a).card ↪o ℝ := (positiveBids a).orderEmbOfFin rfl

noncomputable def allBids {A : Type*} [Fintype A] (a : A → ℝ) : Finset ℝ :=
  insert 0 (positiveBids a)

noncomputable def allOrderedBids {A : Type*} [Fintype A] (a : A → ℝ) :
    Fin (allBids a).card ↪o ℝ := (allBids a).orderEmbOfFin rfl

theorem allBids_card {A : Type*} [Fintype A] (a : A → ℝ) :
    (allBids a).card = (positiveBids a).card + 1 := by
  classical
  unfold allBids
  apply Finset.card_insert_of_notMem
  simp [positiveBids]

theorem allBids_nonneg {A : Type*} [Fintype A] (a : A → ℝ) (b : ℝ) (hb : b ∈ allBids a) :
    0 ≤ b := by
  obtain rfl | hb := Finset.mem_insert.mp hb
  · exact le_rfl
  · exact (Finset.mem_filter.mp hb).2.le

theorem all_bid_index {A : Type*} [Fintype A] (a : A → ℝ) (i : A) (hi : 0 ≤ a i) :
    ∃ j, allOrderedBids a j = a i := by
  classical
  have hmem : a i ∈ allBids a := by
    by_cases hz : a i = 0
    · simp [allBids, hz]
    · have hp : 0 < a i := lt_of_le_of_ne hi (Ne.symm hz)
      simp only [allBids, positiveBids, Finset.mem_insert, Finset.mem_filter]
      exact Or.inr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hp⟩
  let iso := (allBids a).orderIsoOfFin rfl
  refine ⟨iso.symm ⟨a i, hmem⟩, ?_⟩
  exact congrArg Subtype.val (iso.apply_symm_apply ⟨a i, hmem⟩)

theorem all_bid_no_between {A : Type*} [Fintype A] (a : A → ℝ)
    (d : Fin ((allBids a).card - 1)) (i : A) (hi : 0 ≤ a i) :
    a i ≤ adjacentLower (allOrderedBids a) d ∨ adjacentUpper (allOrderedBids a) d ≤ a i := by
  obtain ⟨j, hj⟩ := all_bid_index a i hi
  by_cases h : j.val ≤ d.val
  · left
    rw [← hj]
    exact (allOrderedBids a).monotone h
  · right
    rw [← hj]
    exact (allOrderedBids a).monotone (by change d.val + 1 ≤ j.val; omega)

theorem allOrderedBids_nonneg {A : Type*} [Fintype A] (a : A → ℝ) (j : Fin (allBids a).card) :
    0 ≤ allOrderedBids a j :=
  allBids_nonneg a _ ((allBids a).orderEmbOfFin_mem rfl j)

theorem allOrderedBids_le {A : Type*} [Fintype A] (a : A → ℝ) {P : ℝ}
    (hP : 0 ≤ P) (ha : ∀ i, a i ≤ P) (j : Fin (allBids a).card) : allOrderedBids a j ≤ P := by
  have hmem := (allBids a).orderEmbOfFin_mem rfl j
  obtain hz | hp := Finset.mem_insert.mp hmem
  · have hz' : allOrderedBids a j = 0 := hz
    rw [hz']
    exact hP
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).1
    have hi' : a i = allOrderedBids a j := hi
    rw [← hi']
    exact ha i

noncomputable def lowerBid {A : Type*} [Fintype A] (a : A → ℝ)
    (d : Fin ((positiveBids a).card - 1)) : ℝ := orderedBid a ⟨d.val, by omega⟩

noncomputable def upperBid {A : Type*} [Fintype A] (a : A → ℝ)
    (d : Fin ((positiveBids a).card - 1)) : ℝ := orderedBid a ⟨d.val + 1, by omega⟩

theorem positiveBids_card_le {A : Type*} [Fintype A] (a : A → ℝ) :
    (positiveBids a).card ≤ Fintype.card A := by
  classical
  exact (Finset.card_filter_le _ _).trans (by simpa using Finset.card_image_le (s := Finset.univ) (f := a))

theorem orderedBid_pos {A : Type*} [Fintype A] (a : A → ℝ) (i : Fin (positiveBids a).card) :
    0 < orderedBid a i := by
  have hmem := (positiveBids a).orderEmbOfFin_mem rfl i
  exact (Finset.mem_filter.mp hmem).2

theorem orderedBid_source {A : Type*} [Fintype A] (a : A → ℝ)
    (i : Fin (positiveBids a).card) : ∃ j, a j = orderedBid a i := by
  have hmem := (Finset.mem_filter.mp ((positiveBids a).orderEmbOfFin_mem rfl i)).1
  simpa only [Finset.mem_image, Finset.mem_univ, true_and, orderedBid] using hmem

theorem bid_gap_pos {A : Type*} [Fintype A] (a : A → ℝ)
    (d : Fin ((positiveBids a).card - 1)) : lowerBid a d < upperBid a d := by
  apply (orderedBid a).strictMono
  change d.val < d.val + 1
  omega

theorem exists_bid_segmentation {A : Type*} [Fintype A] (a : A → ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < δ ∧
      (∑ d : Fin ((positiveBids a).card - 1),
        if shiftedLabel δ θ (lowerBid a d) ≠ shiftedLabel δ θ (upperBid a d)
          then 1 / (upperBid a d - lowerBid a d) else 0) ≤
        ((positiveBids a).card - 1 : ℕ) / δ := by
  simpa only [Fintype.card_fin] using exists_shift_cost (lowerBid a) (upperBid a) hδ (bid_gap_pos a)

theorem exists_column_transfer_bound {A : Type*} [Fintype A] (a : A → ℝ)
    {t : ℕ} {m : ℝ} (hpos : 0 < (positiveBids a).card)
    (ht : 1 ≤ t) (hm : 0 < m) (hm1 : m ≤ 1)
    (hlow : ∀ i, 0 < a i → m ≤ a i) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < delta t m ∧
      (∑ d : Fin ((positiveBids a).card - 1),
        if shiftedLabel (delta t m) θ (lowerBid a d) ≠ shiftedLabel (delta t m) θ (upperBid a d)
          then (cutCopies t m (upperBid a d - lowerBid a d) : ℝ) else 0) +
        cutCopies t m (orderedBid a ⟨0, hpos⟩) ≤
          12593 * Fintype.card A * t / m := by
  classical
  let r := (positiveBids a).card
  let δ := delta t m
  let u₀ := orderedBid a ⟨0, hpos⟩
  have hδ : 0 < δ := delta_pos ht hm
  have hδm : δ ≤ m := by
    unfold δ delta
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 128 * t)).2
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    nlinarith [mul_le_mul_of_nonneg_left ht' hm.le]
  obtain ⟨i₀, hi₀⟩ := orderedBid_source a ⟨0, hpos⟩
  have hu₀ : 0 < u₀ := orderedBid_pos a ⟨0, hpos⟩
  have hmu : m ≤ u₀ := by
    change m ≤ orderedBid a ⟨0, hpos⟩
    rw [← hi₀]
    exact hlow i₀ (by rw [hi₀]; exact hu₀)
  have hzeroInv : 1 / u₀ ≤ 1 / δ := one_div_le_one_div_of_le hδ (hδm.trans hmu)
  obtain ⟨θ, hθ0, hθδ, hcost⟩ := exists_bid_segmentation a hδ
  let cut (d : Fin (r - 1)) := shiftedLabel δ θ (lowerBid a d) ≠ shiftedLabel δ θ (upperBid a d)
  have hQ := filtered_cutCopies_le (fun d : Fin (r - 1) => upperBid a d - lowerBid a d)
    cut ht hm hm1 (fun d => sub_pos.mpr (bid_gap_pos a d)) hcost
  have hQzero := cutCopies_le ht hm hm1 hu₀
  have hr : (r : ℝ) ≤ Fintype.card A := by exact_mod_cast positiveBids_card_le a
  have hrpred : ((r - 1 : ℕ) : ℝ) + 1 = r := by exact_mod_cast Nat.sub_add_cancel hpos
  have hinv : ((r - 1 : ℕ) : ℝ) / δ + 1 / u₀ ≤ Fintype.card A / δ := by
    calc
      _ ≤ ((r - 1 : ℕ) : ℝ) / δ + 1 / δ := by linarith
      _ = (r : ℝ) / δ := by rw [← add_div, hrpred]
      _ ≤ Fintype.card A / δ := by gcongr
  have hcnt : 305 * (t : ℝ) / m * (r - 1 : ℕ) + 305 * t / m ≤
      305 * t / m * Fintype.card A := by
    calc
      _ = (305 * (t : ℝ) / m) * r := by
        calc
          _ = (305 * (t : ℝ) / m) * (((r - 1 : ℕ) : ℝ) + 1) := by ring
          _ = _ := by rw [hrpred]
      _ ≤ _ := by gcongr
  have hsum :
      (∑ d : Fin (r - 1), if cut d then (cutCopies t m (upperBid a d - lowerBid a d) : ℝ) else 0) +
        cutCopies t m u₀ ≤ 96 * (Fintype.card A : ℝ) / δ + 305 * t / m * Fintype.card A := by
    simp only [Fintype.card_fin] at hQ
    have hinv' := mul_le_mul_of_nonneg_left hinv (show (0 : ℝ) ≤ 96 by norm_num)
    ring_nf at hQ hQzero hinv' hcnt ⊢
    linarith
  have heq : 96 * (Fintype.card A : ℝ) / δ + 305 * t / m * Fintype.card A =
      12593 * Fintype.card A * t / m := by
    dsimp [δ, delta]
    have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
    field_simp
    ring
  refine ⟨θ, hθ0, hθδ, ?_⟩
  simpa only [heq, cut, δ, u₀] using hsum

theorem exists_all_column_transfer_bound {A : Type*} [Fintype A] (a : A → ℝ)
    {t : ℕ} {m : ℝ} (ht : 1 ≤ t) (hm : 0 < m) (hm1 : m ≤ 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < delta t m ∧
      (∑ d : Fin ((allBids a).card - 1),
        if shiftedLabel (delta t m) θ (adjacentLower (allOrderedBids a) d) ≠
            shiftedLabel (delta t m) θ (adjacentUpper (allOrderedBids a) d)
          then (cutCopies t m (adjacentUpper (allOrderedBids a) d - adjacentLower (allOrderedBids a) d) : ℝ)
          else 0) ≤ 12593 * Fintype.card A * t / m := by
  classical
  let δ := delta t m
  let l := adjacentLower (allOrderedBids a)
  let u := adjacentUpper (allOrderedBids a)
  have hδ : 0 < δ := delta_pos ht hm
  have hlu (d : Fin ((allBids a).card - 1)) : l d < u d :=
    (allOrderedBids a).strictMono (by change d.val < d.val + 1; omega)
  have hcard : (allBids a).card - 1 ≤ Fintype.card A := by
    rw [allBids_card]
    simpa only [Nat.add_sub_cancel] using positiveBids_card_le a
  obtain ⟨θ, hθ0, hθδ, hcost⟩ := exists_shift_cost l u hδ hlu
  let cut (d : Fin ((allBids a).card - 1)) := shiftedLabel δ θ (l d) ≠ shiftedLabel δ θ (u d)
  have hQ := filtered_cutCopies_le (fun d => u d - l d) cut ht hm hm1
    (fun d => sub_pos.mpr (hlu d)) hcost
  have hcardR : (((allBids a).card - 1 : ℕ) : ℝ) ≤ Fintype.card A := by exact_mod_cast hcard
  have hupper : 96 * ((((allBids a).card - 1 : ℕ) : ℝ) / δ) +
      305 * t / m * ((allBids a).card - 1 : ℕ) ≤
      96 * (Fintype.card A : ℝ) / δ + 305 * t / m * Fintype.card A := by
    apply add_le_add
    · calc
        _ = 96 * (((allBids a).card - 1 : ℕ) : ℝ) / δ := by ring
        _ ≤ _ := by gcongr
    · gcongr
  have heq : 96 * (Fintype.card A : ℝ) / δ + 305 * t / m * Fintype.card A =
      12593 * Fintype.card A * t / m := by
    dsimp [δ, delta]
    have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
    field_simp
    ring
  refine ⟨θ, hθ0, hθδ, ?_⟩
  simp only [Fintype.card_fin] at hQ
  have hmain := hQ.trans hupper
  simpa only [heq, l, u, cut, δ] using hmain

end FullSupport

end FairInventories
