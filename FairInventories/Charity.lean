import FairInventories.Basic

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G]

def allocated (x : A → G → ℕ) (z : G) : ℕ := ∑ a, x a z

def pool (k : G → ℕ) (x : A → G → ℕ) : G → ℕ := k - allocated x

theorem util_mono {v : G → ℝ} (hv : ∀ z, 0 ≤ v z) : Monotone (util v) := by
  intro b c h
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h z)) (hv z)

theorem util_drop [DecidableEq G] {v : G → ℝ} {b : G → ℕ} {z : G} (hz : 0 < b z) :
    util v (Function.update b z (b z - 1)) = util v b - v z := by
  classical
  rw [eq_sub_iff_add_eq]
  unfold util
  rw [← Finset.sum_erase_add _ (fun j => v j * (b j : ℝ)) (Finset.mem_univ z),
    ← Finset.sum_erase_add _ (fun j => v j * (Function.update b z (b z - 1) j : ℝ)) (Finset.mem_univ z)]
  simp only [Function.update_self]
  have he : ∀ j ∈ Finset.univ.erase z, Function.update b z (b z - 1) j = b j := by
    intro j hj
    exact Function.update_of_ne (Finset.ne_of_mem_erase hj) ..
  simp only [Finset.sum_congr rfl (fun j hj => congrArg (fun n : ℕ => v j * (n : ℝ)) (he j hj))]
  rw [Nat.cast_sub (by omega : 1 ≤ b z), Nat.cast_one]
  ring

/-- A finite set of agents can keep a partial EFX allocation they all prefer to the pool. -/
theorem exists_charitable (v : A → G → ℝ) (k : G → ℕ) :
    ∃ x, allocated x ≤ k ∧ EFX v x ∧ ∀ i, util (v i) (pool k x) ≤ util (v i) (x i) := by
  classical
  let S : Set (A → G → ℕ) := {x | allocated x ≤ k ∧ EFX v x}
  have hf : S.Finite := by
    refine (Set.finite_Iic (fun _ : A => k)).subset ?_
    intro x hx i z
    exact (Finset.single_le_sum (f := fun a => x a z) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (hx.1 z)
  have hs : hf.toFinset.Nonempty := by
    refine ⟨0, ?_⟩
    simp only [Set.Finite.mem_toFinset]
    exact ⟨fun z => by simp [allocated], by simp [EFX]⟩
  let W (x : A → G → ℕ) := ∑ i, util (v i) (x i)
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image hf.toFinset W hs
  obtain ⟨hcap, he⟩ := hf.mem_toFinset.mp hx
  refine ⟨x, hcap, he, ?_⟩
  by_contra! h
  obtain ⟨i, hi⟩ := h
  let want (b : G → ℕ) := ∃ i, util (v i) (x i) < util (v i) b
  obtain ⟨b, hb, hbmin⟩ := exists_minimal_le_of_wellFoundedLT want (pool k x) ⟨i, hi⟩
  obtain ⟨a, ha⟩ := hbmin.1
  let y := Function.update x a b
  have hyE : EFX v y := by
    intro i j z hz
    have better : util (v i) (x i) ≤ util (v i) (y i) := by
      by_cases h : i = a
      · subst i; simpa [y] using ha.le
      · simp [y, h]
    apply le_trans _ better
    by_cases hj : j = a
    · subst j
      simp only [y, Function.update_self] at hz ⊢
      rw [← util_drop hz]
      by_contra! hbad
      have hd : Function.update b z (b z - 1) ≤ b := by
        intro z'; by_cases h : z' = z <;> simp [h]
      have := hbmin.2 (show want _ from ⟨i, hbad⟩) hd z
      simp only [Function.update_self] at this
      omega
    · simpa [y, hj] using he i j z (by simpa [y, hj] using hz)
  have hcy : allocated y ≤ k := by
    intro z
    have hp : b z ≤ k z - allocated x z := hb z
    have hxz : allocated x z ≤ k z := hcap z
    have hu : allocated y z = (∑ j ∈ Finset.univ.erase a, x j z) + b z := by
      unfold allocated
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
      simp [y, Finset.sum_congr rfl (fun j (hj : j ∈ Finset.univ.erase a) =>
        congrFun (Function.update_of_ne (Finset.ne_of_mem_erase hj) b x) z)]
    have hxsum : (∑ j ∈ Finset.univ.erase a, x j z) + x a z = allocated x z :=
      Finset.sum_erase_add _ _ (Finset.mem_univ a)
    change allocated y z ≤ k z
    calc
      allocated y z = _ := hu
      _ ≤ allocated x z + b z := Nat.add_le_add_right
        ((Nat.le_add_right _ _).trans hxsum.le) _
      _ ≤ k z := by omega
  have hW : W x < W y := by
    unfold W
    rw [← Finset.sum_erase_add _ (fun j => util (v j) (x j)) (Finset.mem_univ a),
      ← Finset.sum_erase_add _ (fun j => util (v j) (y j)) (Finset.mem_univ a)]
    have hsums : (∑ j ∈ Finset.univ.erase a, util (v j) (y j)) =
        ∑ j ∈ Finset.univ.erase a, util (v j) (x j) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [y, Finset.ne_of_mem_erase hj]
    rw [hsums]
    simpa only [y, Function.update_self, add_lt_add_iff_left] using ha
  exact hW.not_ge (hmax y (hf.mem_toFinset.mpr ⟨hcy, hyE⟩))

/-- A globally indifferent agent can take the entire remaining pool. -/
theorem feasibleEFX_of_zero_row (v : A → G → ℝ) (k : G → ℕ) (a : A)
    (ha : ∀ z, v a z = 0) (hv : ∀ i z, 0 ≤ v i z) : FeasibleEFX v k := by
  classical
  let B := {i : A // i ≠ a}
  let w (i : B) := v i.val
  obtain ⟨x, hx, he, hp⟩ := exists_charitable w k
  let y (i : A) := if h : i = a then pool k x else x ⟨i, h⟩
  refine ⟨y, ?_, ?_⟩
  · intro z
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i = a) (fun i => y i z)]
    have hs : (∑ i : {i : A // i = a}, y i z) = pool k x z := by
      let t : {i : A // i = a} := ⟨a, rfl⟩
      rw [Fintype.sum_subsingleton _ t]
      simp [y,t]
    convert_to (∑ i : {i : A // i = a}, y i z) + (∑ i : B, y i z) = k z using 1
    · congr 1; congr 1; ext; simp
    rw [hs]
    have hs' : (∑ i : B, y i.val z) = allocated x z := by
      unfold allocated; apply Finset.sum_congr rfl; intro i hi; simp [y, i.property]
    rw [hs']
    exact Nat.sub_add_cancel (hx z)
  · intro i j z hz
    by_cases hi : i = a
    · subst i; simp [util, ha]
    by_cases hj : j = a
    · subst j
      simp only [y, dite_eq_left rfl, dite_eq_right hi]
      have hi' := hp (⟨i, hi⟩ : B)
      change util (v i) (pool k x) ≤ util (v i) (x ⟨i, hi⟩) at hi'
      linarith [hv i z]
    · simpa [y, hi, hj, w] using
        he (⟨i, hi⟩ : B) (⟨j, hj⟩ : B) z (by simpa [y, hj] using hz)

end FairInventories
