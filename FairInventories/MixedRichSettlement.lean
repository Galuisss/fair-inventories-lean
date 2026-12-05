import FairInventories.MixedSmallGoods
import FairInventories.MixedBalancing
import FairInventories.MixedSeed
import FairInventories.MixedSeparation

namespace FairInventories

variable {A G I : Type*} [Fintype A] [Fintype G] [Fintype I]

noncomputable def classReserveAllocation (f : A → I) (h : I → G) (e : A → ℕ) : A → G → ℕ := by
  classical
  exact fun a => Pi.single (h (f a)) (e a)

noncomputable def classReserveStock (f : A → I) (h : I → G) (B : I → ℕ) (z : G) : ℕ := by
  classical
  exact ∑ i, if h i = z then Fintype.card {a : A // f a = i} * B i else 0

set_option maxHeartbeats 1200000 in
theorem settle_rich_classes (u : A → G → ℝ) (r : I → G → ℝ) (f : A → I)
    (scale : A → ℝ) (J : Set G) (h : I → G) (initial : A → G → ℕ) (stock : G → ℕ) (b : ℕ)
    (hu : ∀ a, u a ⬝ᵥ u a = 1) (hupos : ∀ a z, 0 ≤ u a z)
    (hout : ∀ a z, z ∉ J → u a z = 0)
    (hr : ∀ i z, 0 ≤ r i z) (hr1 : ∀ i z, r i z ≤ 1)
    (hscale : ∀ a, 0 < scale a ∧ scale a ≤ b)
    (hagree : ∀ a z, z ∈ J → u a z = scale a * r (f a) z)
    (hclass : ∀ a i, u a = u i → f a = f i)
    (hcheapJ : ∀ i, h i ∈ J) (hcheap : ∀ i, 0 < r i (h i))
    (hmin : ∀ i z, z ∈ J → 0 < r i z → r i (h i) ≤ r i z)
    (hB : ∀ i, ⌊1 / r i (h i)⌋₊ ≤ b)
    (hprefix : ∀ a i, f a = f i → initial a = initial i)
    (hprefixpos : ∀ a z, 0 < initial a z → z ∈ J ∧ 0 < r (f a) z)
    (hmargin : ∀ a i, f a ≠ f i → 3 * (b : ℝ) + 1 ≤ util (u a) (initial a) - util (u a) (initial i))
    (hstock : ∀ z ∉ J, stock z = 0) :
    ∃ (tail : A → G → ℕ) (e : A → ℕ),
      allocated tail ≤ stock ∧ PositiveOwners (fun a => r (f a)) tail ∧
      (∀ z, allocated tail z < stock z → ∀ a, r (f a) z = 0) ∧
      (∀ a, e a ≤ 2 * b) ∧
      (∀ z, allocated (classReserveAllocation f h e) z =
        classReserveStock f h (fun i => ⌊1 / r i (h i)⌋₊) z) ∧
      (∀ z, classReserveStock f h (fun i => ⌊1 / r i (h i)⌋₊) z ≤ Fintype.card A * b) ∧
      let y := fun a => initial a + tail a + classReserveAllocation f h e a
      EFX u y ∧ MixedSeed u u y b ∧
        (∀ a i, f a ≠ f i → util (u a) (y i) ≤ util (u a) (y a)) ∧
        ∀ a, util (u a) (initial a) ≤ util (u a) (y a) := by
  classical
  obtain ⟨tail, htstock, htcap, htpos, htcomplete⟩ := exists_small_goods_allocation
    (fun a => r (f a)) stock (fun a => hr (f a)) (fun a => hr1 (f a))
  have htout (a : A) (z : G) (hz : z ∉ J) : tail a z = 0 := by
    have hle := (Finset.single_le_sum (fun i _ => Nat.zero_le (tail i z)) (Finset.mem_univ a)).trans (htstock z)
    rw [hstock z hz] at hle
    exact Nat.eq_zero_of_le_zero hle
  have htrel (a i : A) : util (u a) (tail i) = scale a * util (r (f a)) (tail i) := by
    rw [← util_row_scale]
    apply util_eq_on_positive_support
    intro z hz
    apply hagree a z
    by_contra hn
    rw [htout i z hn] at hz
    omega
  let C (i : I) := {a : A // f a = i}
  have hres : ∀ i : I, ∃ E : C i → ℕ,
      (∑ a, E a) = Fintype.card (C i) * ⌊1 / r i (h i)⌋₊ ∧
      (∀ a, E a ≤ 2 * ⌊1 / r i (h i)⌋₊) ∧
      ∀ a j, (util (r i) (tail j.val) + r i (h i) * E j) -
        (util (r i) (tail a.val) + r i (h i) * E a) ≤ r i (h i) := by
    intro i
    apply exists_floor_cheapest_reserve (fun a : C i => util (r i) (tail a.val))
      (r i (h i)) (hcheap i) (hr1 i (h i))
    intro a j
    have hg := htcap a.val j.val
    simpa [a.property] using hg
  choose E hE using hres
  let e : A → ℕ := fun a => E (f a) ⟨a, rfl⟩
  have heclass (i : I) (a : C i) : e a.val = E i a := by
    rcases a with ⟨a, ha⟩
    change e a = E i ⟨a, ha⟩
    subst i
    rfl
  have heb (a : A) : e a ≤ 2 * b :=
    ((hE (f a)).2.1 ⟨a, rfl⟩).trans (Nat.mul_le_mul_left 2 (hB (f a)))
  let pay := classReserveAllocation f h e
  have hpay (a : A) : pay a = Pi.single (h (f a)) (e a) := rfl
  have hpayutil (a i : A) : util (u a) (pay i) = u a (h (f i)) * e i := by
    rw [hpay, util_single]
  have hpayrel (a i : A) : util (u a) (pay i) = scale a * util (r (f a)) (pay i) := by
    rw [hpay, util_single, util_single, hagree a (h (f i)) (hcheapJ (f i))]
    ring
  have hpaystock (z : G) : allocated pay z =
      classReserveStock f h (fun i => ⌊1 / r i (h i)⌋₊) z := by
    rw [allocated, ← Fintype.sum_fiberwise f (fun a => pay a z)]
    apply Finset.sum_congr rfl
    intro i _
    change (∑ a : C i, pay a.val z) = _
    have he (a : C i) : pay a.val z = if h i = z then E i a else 0 := by
      rw [hpay, a.property, heclass i a]
      by_cases hz : h i = z <;> simp [Pi.single_apply, hz, eq_comm]
    simp_rw [he]
    by_cases hz : h i = z
    · simpa [classReserveStock, hz] using (hE i).1
    · simp [classReserveStock, hz]
  have hpaycost (z : G) : classReserveStock f h (fun i => ⌊1 / r i (h i)⌋₊) z ≤ Fintype.card A * b := by
    calc
      _ ≤ ∑ i : I, Fintype.card (C i) * ⌊1 / r i (h i)⌋₊ := by
        apply Finset.sum_le_sum
        intro i _
        dsimp [classReserveStock, C]
        split_ifs <;> omega
      _ ≤ ∑ i : I, Fintype.card (C i) * b := by
        apply Finset.sum_le_sum
        intro i _
        exact Nat.mul_le_mul_left _ (hB i)
      _ = ∑ _a : A, b := by
        simpa only [C, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] using
          Fintype.sum_fiberwise' f (fun _i : I => b)
      _ = _ := by simp
  let y : A → G → ℕ := fun a => initial a + tail a + pay a
  have hyrel (a i : A) : util (u a) (y i) = scale a * util (r (f a)) (y i) := by
    rw [← util_row_scale]
    apply util_eq_on_positive_support
    intro z hz
    have hzJ : z ∈ J := by
      by_contra hn
      have hp0 : initial i z = 0 := by
        by_contra hne
        exact hn (hprefixpos i z (Nat.pos_of_ne_zero hne)).1
      have ht0 := htout i z hn
      have hpay0 : pay i z = 0 := by
        rw [hpay]
        have hne : z ≠ h (f i) := by intro he; subst z; exact hn (hcheapJ (f i))
        simp [Pi.single_apply, hne]
      change 0 < initial i z + tail i z + pay i z at hz
      omega
    exact hagree a z hzJ
  have hwithin (a i : A) (hai : f a = f i) :
      util (r (f a)) (y i) - util (r (f a)) (y a) ≤ r (f a) (h (f a)) := by
    let a' : C (f a) := ⟨a, rfl⟩
    let i' : C (f a) := ⟨i, hai.symm⟩
    have hg := (hE (f a)).2.2 a' i'
    have hea : e a = E (f a) a' := heclass (f a) a'
    have hei : e i = E (f a) i' := heclass (f a) i'
    have hprefixeq := hprefix a i hai
    simp only [y, util_add, hpay, util_single]
    rw [← hai, ← hprefixeq, hea, hei]
    dsimp [a', i'] at hg
    linarith
  have hprice (a i : A) (hai : f a = f i) (z : G) (hz : 0 < y i z) :
      scale a * r (f a) (h (f a)) ≤ u a z := by
    have hpos : z ∈ J ∧ 0 < r (f a) z := by
      by_cases hp : 0 < initial i z
      · have hh := hprefixpos i z hp
        exact ⟨hh.1, by simpa [← hai] using hh.2⟩
      by_cases ht : 0 < tail i z
      · have hzJ : z ∈ J := by by_contra hn; rw [htout i z hn] at ht; omega
        exact ⟨hzJ, by simpa [← hai] using htpos i z ht⟩
      have hpaypos : 0 < pay i z := by change 0 < initial i z + tail i z + pay i z at hz; omega
      have hzh : z = h (f i) := by
        by_contra hn
        simp [hpay, Pi.single_apply, hn] at hpaypos
      exact ⟨by simpa [hzh] using hcheapJ (f i), by simpa [hzh, ← hai] using hcheap (f a)⟩
    rw [hagree a z hpos.1]
    exact mul_le_mul_of_nonneg_left (hmin (f a) z hpos.1 hpos.2) (hscale a).1.le
  have hcross (a i : A) (hai : f a ≠ f i) : util (u a) (y i) ≤ util (u a) (y a) := by
    have hm := hmargin a i hai
    have ht := htcap a i
    have hscaleBound := (hscale a).2
    have htunit : util (u a) (tail i) - util (u a) (tail a) ≤ b := by
      rw [htrel, htrel]
      have hmul := mul_le_mul_of_nonneg_left ht (hscale a).1.le
      nlinarith
    have hpmax : util (u a) (pay i) ≤ 2 * (b : ℝ) := by
      rw [hpayutil]
      have hcoord := (le_abs_self _).trans (abs_coord_le_one_of_dot_self_eq_one (hu a) (h (f i)))
      have hcount : (e i : ℝ) ≤ 2 * b := by exact_mod_cast heb i
      have hmul := mul_le_mul_of_nonneg_right hcoord (Nat.cast_nonneg (e i) : (0 : ℝ) ≤ e i)
      nlinarith
    have hpown : 0 ≤ util (u a) (pay a) :=
      Finset.sum_nonneg fun z _ => mul_nonneg (hupos a z) (Nat.cast_nonneg _)
    simp only [y, util_add]
    linarith
  have hfair : EFX u y := by
    intro a i z hz
    by_cases hai : f a = f i
    · have hg := hwithin a i hai
      have hmul := mul_le_mul_of_nonneg_left hg (hscale a).1.le
      have hp := hprice a i hai z hz
      rw [hyrel, hyrel]
      nlinarith
    · exact (sub_le_self _ (hupos a z)).trans (hcross a i hai)
  have hclassPrice (a i : A) (hai : f a = f i) (z : G) (huz : 0 < u a z) :
      util (u a) (y i) - util (u a) (y a) ≤ u a z := by
    have hzJ : z ∈ J := by by_contra hn; rw [hout a z hn] at huz; linarith
    have hrz : 0 < r (f a) z := by rw [hagree a z hzJ] at huz; nlinarith [(hscale a).1]
    have hg := hwithin a i hai
    have hm := mul_le_mul_of_nonneg_left hg (hscale a).1.le
    have hp := mul_le_mul_of_nonneg_left (hmin (f a) z hzJ hrz) (hscale a).1.le
    rw [hyrel, hyrel, hagree a z hzJ]
    nlinarith
  have hseed : MixedSeed u u y b := by
    refine ⟨fun a i _ => hfair a i, ?_, ?_, ?_⟩
    · intro a i hai z hz
      exact hclassPrice a i (hclass a i hai) z hz
    · intro a _ i
      by_cases hai : f a = f i
      · have hp := hcheap (f a)
        have huz : 0 < u a (h (f a)) := by
          rw [hagree a _ (hcheapJ (f a))]
          exact mul_pos (hscale a).1 hp
        have hg := hclassPrice a i hai (h (f a)) huz
        have hcoord := (le_abs_self _).trans (abs_coord_le_one_of_dot_self_eq_one (hu a) (h (f a)))
        have hb : (1 : ℝ) ≤ b := by
          have := (hscale a).2
          have hBp : 1 ≤ ⌊1 / r (f a) (h (f a))⌋₊ :=
            (Nat.one_le_floor_iff _).2 ((le_div_iff₀ (hcheap (f a))).2 (by simpa using hr1 (f a) (h (f a))))
          exact_mod_cast hBp.trans (hB (f a))
        linarith
      · have hg := hcross a i hai
        have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
        linarith
    · intro a ha
      have he := hu a
      simp [ha] at he
  have hleft (z : G) (hz : allocated tail z < stock z) (a : A) : r (f a) z = 0 := by
    by_contra hn
    have hp : 0 < r (f a) z := lt_of_le_of_ne (hr (f a) z) (Ne.symm hn)
    have he := htcomplete z ⟨a, hp⟩
    omega
  refine ⟨tail, e, htstock, htpos, hleft, heb, hpaystock, hpaycost, ?_⟩
  refine ⟨hfair, hseed, hcross, ?_⟩
  intro a
  have ht0 : 0 ≤ util (u a) (tail a) := Finset.sum_nonneg fun z _ => mul_nonneg (hupos a z) (Nat.cast_nonneg _)
  have hp0 : 0 ≤ util (u a) (pay a) := Finset.sum_nonneg fun z _ => mul_nonneg (hupos a z) (Nat.cast_nonneg _)
  simp only [y, util_add]
  linarith

end FairInventories
