import FairInventories.MixedSeparation

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G]

theorem exists_agent_separating_menu (u : A → G → ℝ) (T σ : ℝ) (H : ℕ)
    (hu : ∀ a, u a ≠ 0 → u a ⬝ᵥ u a = 1) (hupos : ∀ a z, 0 ≤ u a z)
    (hT : 0 ≤ T) (hσ : 0 < σ)
    (hsep : ∀ a b, u a ≠ 0 → u b ≠ 0 → u a ≠ u b → σ ^ 2 ≤ 1 - u a ⬝ᵥ u b)
    (hH : Real.sqrt 2 * (T + 1) / σ ≤ H) :
    ∃ y : A → G → ℕ,
      (∀ a b, u a = u b → y a = y b) ∧
      (∀ a, u a = 0 → y a = 0) ∧
      (∀ a z, 0 < y a z → 0 < u a z) ∧
      (∀ a b, u a ≠ 0 → u b ≠ 0 → u a ≠ u b →
        2 * T ≤ util (u a) (y a) - util (u a) (y b)) ∧
      (∀ a z, y a z ≤ 2 * Fintype.card A * H) ∧
      ∀ z, (∑ a, y a z) ≤ 2 * Fintype.card A ^ 2 * H := by
  classical
  let C := {r : Set.range u // r.val ≠ 0}
  letI : Fintype C := Fintype.ofFinite C
  let w : C → G → ℝ := fun c => c.val.val
  have hw (c : C) : w c ⬝ᵥ w c = 1 := by
    obtain ⟨a, ha⟩ := c.val.property
    change c.val.val ⬝ᵥ c.val.val = 1
    rw [← ha]
    exact hu a (by simpa [ha] using c.property)
  have hwpos (c : C) (z : G) : 0 ≤ w c z := by
    obtain ⟨a, ha⟩ := c.val.property
    simpa [w, ha] using hupos a z
  have hwsep (i j : C) (hij : i ≠ j) : σ ^ 2 ≤ 1 - w i ⬝ᵥ w j := by
    obtain ⟨a, ha⟩ := i.val.property
    obtain ⟨b, hb⟩ := j.val.property
    have hab : u a ≠ u b := by
      intro he
      apply hij
      apply Subtype.ext
      apply Subtype.ext
      simpa [ha, hb] using he
    simpa [w, ha, hb] using hsep a b (by simpa [ha] using i.property)
      (by simpa [hb] using j.property) hab
  obtain ⟨x, hxgap, hxbound, hxpos⟩ :=
    exists_positive_separating_menu w T σ H hw hwpos hT hσ hwsep hH
  have hcardrange : Fintype.card (Set.range u) ≤ Fintype.card A := by
    apply Fintype.card_le_of_surjective (fun a : A => (⟨u a, ⟨a, rfl⟩⟩ : Set.range u))
    rintro ⟨r, a, rfl⟩
    exact ⟨a, rfl⟩
  have hcard : Fintype.card C ≤ Fintype.card A :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hcardrange
  let idx (a : A) (ha : u a ≠ 0) : C := ⟨⟨u a, ⟨a, rfl⟩⟩, ha⟩
  let y : A → G → ℕ := fun a => if ha : u a = 0 then 0 else x (idx a ha)
  have hy (a : A) (ha : u a ≠ 0) : y a = x (idx a ha) := by simp [y, ha]
  have hbound (a : A) (z : G) : y a z ≤ 2 * Fintype.card A * H := by
    by_cases ha : u a = 0
    · simp [y, ha]
    · rw [hy a ha]
      exact (hxbound (idx a ha) z).trans (by gcongr)
  refine ⟨y, ?_, ?_, ?_, ?_, hbound, ?_⟩
  · intro a b hab
    by_cases ha : u a = 0
    · have hb : u b = 0 := hab.symm.trans ha
      simp [y, ha, hb]
    · have hb : u b ≠ 0 := by simpa [← hab] using ha
      rw [hy a ha, hy b hb]
      congr 1
      apply Subtype.ext
      apply Subtype.ext
      exact hab
  · intro a ha; simp [y, ha]
  · intro a z hz
    by_cases ha : u a = 0
    · simp [y, ha] at hz
    · rw [hy a ha] at hz
      exact hxpos (idx a ha) z hz
  · intro a b ha hb hab
    rw [hy a ha, hy b hb]
    apply hxgap (idx a ha) (idx b hb)
    intro he
    apply hab
    exact congrArg (fun c : C => c.val.val) he
  · intro z
    calc
      _ ≤ ∑ _a : A, 2 * Fintype.card A * H := Finset.sum_le_sum fun a _ => hbound a z
      _ = _ := by simp; ring

theorem exists_agent_reference_menu (u : A → G → ℝ) (ref : A) (T σ : ℝ) (H : ℕ)
    (hu : ∀ a, u a ⬝ᵥ u a = 1) (hupos : ∀ a z, 0 ≤ u a z)
    (hT : 0 ≤ T) (hσ : 0 < σ)
    (hsep : ∀ a i, u a ≠ u i → σ ^ 2 ≤ 1 - u a ⬝ᵥ u i)
    (hH : Real.sqrt 2 * (T + 1) / σ ≤ H) :
    ∃ y : A → G → ℕ,
      (∀ a i, u a = u i → y a = y i) ∧
      (∀ a z, 0 < y a z → 0 < u a z) ∧ EF u y ∧
      (∀ a i, u a = u ref → u i ≠ u ref →
        T ≤ util (u a) (y a) - util (u a) (y i)) ∧
      (∀ a i, u a ≠ u ref → u i = u ref →
        T ≤ util (u a) (y a) - util (u a) (y i)) ∧
      ∀ a z, y a z ≤ 2 * H := by
  classical
  let C := Set.range u
  letI : Fintype C := Fintype.ofFinite C
  let idx (a : A) : C := ⟨u a, ⟨a, rfl⟩⟩
  let w : C → G → ℝ := fun c => c.val
  have hw (i : C) : w i ⬝ᵥ w i = 1 := by
    obtain ⟨a, ha⟩ := i.property
    simpa [w, ha] using hu a
  have hws (i j : C) (hij : i ≠ j) : σ ^ 2 ≤ 1 - w i ⬝ᵥ w j := by
    obtain ⟨a, ha⟩ := i.property
    obtain ⟨b, hb⟩ := j.property
    have hab : u a ≠ u b := by intro he; exact hij (Subtype.ext (by simpa [ha, hb] using he))
    simpa [w, ha, hb] using hsep a b hab
  obtain ⟨b, hb0, hbEF, hbmargin, hbbound⟩ :=
    exists_reference_integer_menu w (idx ref) T σ H hw hT hσ hws hH
  have hnonnegative (a : A) (z : G) : 0 ≤ b (idx a) z + (H : ℤ) := by
    have hlow := (abs_le.mp (hbbound (idx a) z)).1
    have : (0 : ℝ) ≤ (b (idx a) z : ℝ) + H := by linarith
    exact_mod_cast this
  let y : A → G → ℕ := fun a z => if u a z = 0 then 0 else (b (idx a) z + (H : ℤ)).toNat
  have hcast (a : A) (z : G) : ((b (idx a) z + (H : ℤ)).toNat : ℝ) = (b (idx a) z : ℝ) + H := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (hnonnegative a z)]
    push_cast
    rfl
  have hyle (a : A) (z : G) : (y a z : ℝ) ≤ (b (idx a) z : ℝ) + H := by
    dsimp [y]
    split_ifs
    · exact_mod_cast hnonnegative a z
    · exact (hcast a z).le
  have hown (a : A) : util (u a) (y a) = u a ⬝ᵥ (fun z => (b (idx a) z : ℝ) + H) := by
    apply Finset.sum_congr rfl
    intro z _
    dsimp [y]
    split_ifs with hz
    · simp [hz]
    · rw [hcast]
  have hother (a i : A) : util (u a) (y i) ≤ u a ⬝ᵥ (fun z => (b (idx i) z : ℝ) + H) :=
    Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hyle i z) (hupos a z)
  have htransfer (a i : A) {T' : ℝ}
      (hm : T' ≤ u a ⬝ᵥ (fun z => (b (idx a) z : ℝ)) -
        u a ⬝ᵥ (fun z => (b (idx i) z : ℝ))) :
      T' ≤ util (u a) (y a) - util (u a) (y i) := by
    rw [hown]
    have ht := hother a i
    have haeq : u a ⬝ᵥ (fun z => (b (idx a) z : ℝ) + H) =
        u a ⬝ᵥ (fun z => (b (idx a) z : ℝ)) + u a ⬝ᵥ (fun _ => (H : ℝ)) := dotProduct_add _ _ _
    have hieq : u a ⬝ᵥ (fun z => (b (idx i) z : ℝ) + H) =
        u a ⬝ᵥ (fun z => (b (idx i) z : ℝ)) + u a ⬝ᵥ (fun _ => (H : ℝ)) := dotProduct_add _ _ _
    rw [haeq]
    rw [hieq] at ht
    linarith
  refine ⟨y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a i hai
    have he : idx a = idx i := Subtype.ext hai
    ext z
    simp [y, hai, he]
  · intro a z hz
    have hne : u a z ≠ 0 := by intro hn; simp [y, hn] at hz
    exact lt_of_le_of_ne (hupos a z) (Ne.symm hne)
  · intro a i
    have hm := hbEF (idx a) (idx i)
    have ht := htransfer a i (sub_nonneg.mpr hm)
    linarith
  · intro a i ha hi
    have hea : idx a = idx ref := Subtype.ext ha
    have hei : idx i ≠ idx ref := by intro he; exact hi (congrArg Subtype.val he)
    apply htransfer
    have hm := (hbmargin (idx i) hei).2
    rw [hea, hb0]
    simpa [w, idx, dotProduct, ha] using neg_le_neg hm
  · intro a i ha hi
    have hea : idx a ≠ idx ref := by intro he; exact ha (congrArg Subtype.val he)
    have hei : idx i = idx ref := Subtype.ext hi
    apply htransfer
    have hm := (hbmargin (idx a) hea).1
    rw [hei, hb0]
    simpa [w, idx, dotProduct] using hm
  · intro a z
    have hl := hyle a z
    have hu := (abs_le.mp (hbbound (idx a) z)).2
    have hbound : (y a z : ℝ) ≤ 2 * H := by linarith
    exact_mod_cast hbound

end FairInventories
