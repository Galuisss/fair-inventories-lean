import FairInventories.FullTransfers

namespace FairInventories

namespace FullSupport

noncomputable def shiftedLabel (δ θ a : ℝ) : ℤ := ⌊a / δ - θ / δ⌋

noncomputable def discreteLabel (δ : ℝ) (N : ℕ) (j : ZMod N) (a : ℝ) : ℤ :=
  ⌊a / δ - (j.val : ℝ) / N⌋

theorem shiftedLabel_monotone {δ θ : ℝ} (hδ : 0 < δ) : Monotone (shiftedLabel δ θ) := by
  intro x y hxy
  apply Int.floor_mono
  gcongr

theorem discrete_cut_count {δ l u : ℝ} (hδ : 0 < δ) (hlu : l ≤ u)
    (N : ℕ) [NeZero N] :
    ((Finset.univ.filter fun j : ZMod N => discreteLabel δ N j l ≠ discreteLabel δ N j u).card : ℝ) ≤
      (N : ℝ) * (u - l) / δ + 1 := by
  classical
  have hn : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hnR : (0 : ℝ) < N := by exact_mod_cast hn
  let L : ℝ := (N : ℝ) * l / δ
  let U : ℝ := (N : ℝ) * u / δ
  let ints := Finset.Ioc ⌊L⌋ ⌊U⌋
  let cuts := Finset.univ.filter fun j : ZMod N => discreteLabel δ N j l ≠ discreteLabel δ N j u
  have hsubset : cuts ⊆ ints.image (fun k : ℤ => (k : ZMod N)) := by
    intro j hj
    have hjcut : discreteLabel δ N j l ≠ discreteLabel δ N j u := (Finset.mem_filter.mp hj).2
    have hlabelle : discreteLabel δ N j l ≤ discreteLabel δ N j u := by
      apply Int.floor_mono
      gcongr
    let q : ℤ := discreteLabel δ N j l + 1
    have hqlt : l / δ - (j.val : ℝ) / N < q := by
      exact_mod_cast Int.lt_floor_add_one (l / δ - (j.val : ℝ) / N)
    have hqle : q ≤ discreteLabel δ N j u := by dsimp [q]; omega
    have hqu : (q : ℝ) ≤ u / δ - (j.val : ℝ) / N := by
      exact (Int.cast_le.mpr hqle).trans (Int.floor_le _)
    let k : ℤ := (N : ℤ) * q + j.val
    have hcast : (k : ℝ) = (N : ℝ) * q + j.val := by simp [k]
    have hleft : L < k := by
      have h := mul_lt_mul_of_pos_left hqlt hnR
      have heq : (N : ℝ) * (l / δ - (j.val : ℝ) / N) = L - j.val := by
        dsimp [L]
        field_simp
      rw [heq] at h
      rw [hcast]
      linarith
    have hright : (k : ℝ) ≤ U := by
      have h := mul_le_mul_of_nonneg_left hqu hnR.le
      have heq : (N : ℝ) * (u / δ - (j.val : ℝ) / N) = U - j.val := by
        dsimp [U]
        field_simp
      rw [heq] at h
      rw [hcast]
      linarith
    refine Finset.mem_image.mpr ⟨k, ?_, ?_⟩
    · exact Finset.mem_Ioc.mpr ⟨Int.floor_lt.mpr hleft, Int.le_floor.mpr hright⟩
    · simp [k]
  have hcard : cuts.card ≤ ints.card :=
    (Finset.card_le_card hsubset).trans (Finset.card_image_le)
  have hLU : L ≤ U := by dsimp [L, U]; gcongr
  have hfloor : ⌊L⌋ ≤ ⌊U⌋ := Int.floor_mono hLU
  have hicard : (ints.card : ℝ) = (⌊U⌋ : ℤ) - ⌊L⌋ := by
    exact_mod_cast Int.card_Ioc_of_le ⌊L⌋ ⌊U⌋ hfloor
  have hcardR : (cuts.card : ℝ) ≤ ints.card := by exact_mod_cast hcard
  have hL := Int.sub_one_lt_floor L
  have hU := Int.floor_le U
  have hlen : U - L = (N : ℝ) * (u - l) / δ := by dsimp [L, U]; ring
  change (cuts.card : ℝ) ≤ _
  rw [hicard] at hcardR
  linarith

theorem exists_discrete_shift_cost {D : Type*} [Fintype D]
    (l u : D → ℝ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hlu : ∀ d, l d < u d) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < δ ∧
      (∑ d, if shiftedLabel δ θ (l d) ≠ shiftedLabel δ θ (u d)
        then 1 / (u d - l d) else 0) ≤ Fintype.card D / δ + ε := by
  classical
  let gap (d : D) := u d - l d
  have hg (d : D) : 0 < gap d := sub_pos.mpr (hlu d)
  let invSum : ℝ := ∑ d, 1 / gap d
  obtain ⟨N, hN⟩ := exists_nat_gt (invSum / ε)
  let M := N + 1
  have hM : 0 < M := by dsimp [M]; omega
  have : NeZero M := ⟨ne_of_gt hM⟩
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have herror : invSum / (M : ℝ) ≤ ε := by
    apply (div_le_iff₀ hMR).2
    have hN' := (div_lt_iff₀ hε).mp hN
    dsimp [M]
    push_cast
    nlinarith
  let cost (j : ZMod M) : ℝ :=
    ∑ d, if discreteLabel δ M j (l d) ≠ discreteLabel δ M j (u d) then 1 / gap d else 0
  have hsum : (∑ j, cost j) ≤ (M : ℝ) * (Fintype.card D / δ + ε) := by
    dsimp [cost]
    rw [Finset.sum_comm]
    have hcol (d : D) :
        (∑ j : ZMod M, if discreteLabel δ M j (l d) ≠ discreteLabel δ M j (u d)
          then 1 / gap d else 0) ≤ (M : ℝ) / δ + 1 / gap d := by
      have hc := discrete_cut_count hδ (hlu d).le M
      have heq :
          (∑ j : ZMod M, if discreteLabel δ M j (l d) ≠ discreteLabel δ M j (u d)
            then 1 / gap d else 0) =
          ((Finset.univ.filter fun j : ZMod M =>
            discreteLabel δ M j (l d) ≠ discreteLabel δ M j (u d)).card : ℝ) / gap d := by
        simp [Finset.sum_ite, div_eq_mul_inv]
      rw [heq]
      apply (div_le_iff₀ (hg d)).2
      have heq' : ((M : ℝ) / δ + 1 / gap d) * gap d = (M : ℝ) * gap d / δ + 1 := by
        field_simp [ne_of_gt (hg d), ne_of_gt hδ]
      rw [heq']
      simpa only [gap] using hc
    calc
      _ ≤ ∑ d, ((M : ℝ) / δ + 1 / gap d) := Finset.sum_le_sum fun d _ => hcol d
      _ = Fintype.card D * ((M : ℝ) / δ) + invSum := by
        simp [Finset.sum_add_distrib, invSum]
      _ ≤ (M : ℝ) * (Fintype.card D / δ + ε) := by
        have he := (div_le_iff₀ hMR).mp herror
        ring_nf at he ⊢
        linarith
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min cost
  have hmin : (M : ℝ) * cost j₀ ≤ ∑ j, cost j := by
    calc
      _ = ∑ _j : ZMod M, cost j₀ := by simp [ZMod.card]
      _ ≤ _ := Finset.sum_le_sum fun j _ => hj₀ j
  have hc : cost j₀ ≤ Fintype.card D / δ + ε := by nlinarith
  let θ := (j₀.val : ℝ) * δ / M
  have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have hθδ : θ < δ := by
    apply (div_lt_iff₀ hMR).2
    have hjval : (j₀.val : ℝ) < M := by exact_mod_cast ZMod.val_lt j₀
    nlinarith
  have hlabel (a : ℝ) : shiftedLabel δ θ a = discreteLabel δ M j₀ a := by
    unfold shiftedLabel discreteLabel
    congr 1
    dsimp [θ]
    field_simp
  refine ⟨θ, hθ0, hθδ, ?_⟩
  simpa only [hlabel, cost, gap] using hc

theorem exists_shift_cost {D : Type*} [Fintype D]
    (l u : D → ℝ) {δ : ℝ} (hδ : 0 < δ) (hlu : ∀ d, l d < u d) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < δ ∧
      (∑ d, if shiftedLabel δ θ (l d) ≠ shiftedLabel δ θ (u d)
        then 1 / (u d - l d) else 0) ≤ Fintype.card D / δ := by
  classical
  let cutSet (θ : ℝ) := Finset.univ.filter fun d : D =>
    shiftedLabel δ θ (l d) ≠ shiftedLabel δ θ (u d)
  let cost (S : Finset D) : ℝ := ∑ d ∈ S, 1 / (u d - l d)
  let family := Finset.univ.powerset.filter fun S : Finset D =>
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < δ ∧ cutSet θ = S
  have hcost (θ : ℝ) : cost (cutSet θ) =
      ∑ d, if shiftedLabel δ θ (l d) ≠ shiftedLabel δ θ (u d)
        then 1 / (u d - l d) else 0 := by
    simp only [cost, cutSet, Finset.sum_filter]
  have hfamily : family.Nonempty := by
    refine ⟨cutSet 0, ?_⟩
    simp only [family, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.subset_univ _, 0, le_rfl, hδ, rfl⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image family cost hfamily
  obtain ⟨θ, hθ0, hθδ, hθS⟩ := (Finset.mem_filter.mp hS).2
  have hbound : cost S ≤ Fintype.card D / δ := by
    by_contra h
    have hpos : 0 < (cost S - Fintype.card D / δ) / 2 := by linarith
    obtain ⟨θ', hθ'0, hθ'δ, hθ'cost⟩ := exists_discrete_shift_cost l u hδ hpos hlu
    have hθ'family : cutSet θ' ∈ family := by
      simp only [family, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.subset_univ _, θ', hθ'0, hθ'δ, rfl⟩
    have hmin' := hmin (cutSet θ') hθ'family
    rw [hcost θ'] at hmin'
    linarith
  refine ⟨θ, hθ0, hθδ, ?_⟩
  rw [← hcost θ, hθS]
  exact hbound

theorem same_label_diameter {δ θ a b : ℝ} (hδ : 0 < δ)
    (hab : shiftedLabel δ θ a = shiftedLabel δ θ b) : |a - b| < δ := by
  have ha0 := Int.floor_le (a / δ - θ / δ)
  have ha1 := Int.lt_floor_add_one (a / δ - θ / δ)
  have hb0 := Int.floor_le (b / δ - θ / δ)
  have hb1 := Int.lt_floor_add_one (b / δ - θ / δ)
  unfold shiftedLabel at hab
  rw [hab] at ha0 ha1
  have hab1 : (a - b) / δ < 1 := by rw [sub_div]; linarith
  have hba1 : (b - a) / δ < 1 := by rw [sub_div]; linarith
  have habδ := (div_lt_iff₀ hδ).mp hab1
  have hbaδ := (div_lt_iff₀ hδ).mp hba1
  apply abs_lt.mpr
  constructor <;> linarith

end FullSupport

end FairInventories
