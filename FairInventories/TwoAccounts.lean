import Mathlib

namespace FairInventories

variable {A : Type*} [Fintype A] [Nonempty A]

theorem equal_counts (N : ℕ) : ∃ x : A → ℕ, (∑ a, x a) = N ∧
    ∀ a, x a = N / Fintype.card A ∨ x a = N / Fintype.card A + 1 := by
  classical
  let n := Fintype.card A
  obtain ⟨S,_,hS⟩ := Finset.exists_subset_card_eq (s := Finset.univ (α := A))
    (show N % n ≤ Finset.univ.card by simpa only [Finset.card_univ] using (Nat.mod_lt N Fintype.card_pos).le)
  let x (a : A) := N/n + if a ∈ S then 1 else 0
  refine ⟨x,?_,?_⟩
  · simpa [x,Finset.sum_add_distrib,hS,n,Nat.add_comm] using Nat.mod_add_div N n
  · intro a; by_cases h : a ∈ S <;> simp [x,h,n]

private theorem top_up (s : A → ℝ) (p : ℝ) (hp : 0 ≤ p) (r : ℕ) (hs : ∀ i j, s j - s i ≤ p) :
    ∃ x : A → ℕ, (∑ a, x a) = r ∧ ∀ i j, s j + x j * p - (s i + x i * p) ≤ p := by
  classical
  induction r with
  | zero => exact ⟨0,by simp,by simpa using hs⟩
  | succ r ih =>
    obtain ⟨x,ht,hx⟩ := ih
    obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ (fun i => s i + x i*p) Finset.univ_nonempty
    let y (i : A) := x i + if i = a then 1 else 0
    refine ⟨y,by simp [y,Finset.sum_add_distrib,ht],?_⟩
    intro i j
    by_cases hi : i = a <;> by_cases hj : j = a <;> simp [y,hi,hj,add_mul] <;>
      first | linarith [hx i j,hx a j,ha i (Finset.mem_univ i)] | positivity

/-- Make an exact number of expensive payments, then choose the cheap payments
in the prescribed residue. Only the ratio of the two prices enters the budget. -/
theorem two_price_residue (large small : ℝ) (hs : 0 < small) (hl : 0 ≤ large)
    (b N d r : ℕ) (hd : 0 < d) (hr : r < d) (hprice : large ≤ b * small) :
    ∃ x y : A → ℕ, (∑ a, x a) = N ∧ (∑ a, y a) % d = r ∧
      (∀ a, x a ≤ N ∧ y a ≤ b+d) ∧
      ∀ i j, (large * x j + small * y j) - (large * x i + small * y i) ≤ small := by
  classical
  obtain ⟨x,hx,hfloor⟩ := equal_counts (A := A) N
  let f := N / Fintype.card A
  let B := ⌈large/small⌉₊
  have hB : B ≤ b := Nat.ceil_le.mpr ((div_le_iff₀ hs).mpr hprice)
  have hB₁ : large ≤ B * small := (div_le_iff₀ hs).mp (Nat.le_ceil _)
  have hB₂ : (B : ℝ)*small < large+small := by
    have hh := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hl hs.le)) hs
    rwa [add_mul,div_mul_cancel₀ _ hs.ne',one_mul] at hh
  let init (i : A) := if x i = f then B else 0
  let s (i : A) := large * x i + small * init i
  have low (i : A) : large * ((f : ℝ)+1) ≤ s i ∧ s i ≤ large * ((f : ℝ)+1)+small := by
    rcases hfloor i with he | he
    · change x i = f at he
      simp only [s,init,he,ite_eq_left rfl,ite_true]
      constructor <;> linarith
    · change x i = f+1 at he
      have hne : x i ≠ f := by omega
      simp [s,init,hne,he,hs.le]
  let total := ∑ i, init i
  let tail := (r + (d - total % d)) % d
  have hmod : (total+tail) % d = r := by
    simp only [tail,Nat.add_mod_mod]
    have h₁ := Nat.mod_lt total hd
    have h₂ := Nat.mod_add_div total d
    have heq : total + (r + (d-total%d)) = r+d*(total/d+1) := by rw [Nat.mul_add_one]; omega
    rw [heq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  obtain ⟨e,he,hes⟩ := top_up s small hs.le tail (by intro i j; linarith [(low j).2,(low i).1])
  let y (i : A) := init i + e i
  refine ⟨x,y,hx,?_,?_,?_⟩
  · simpa [y,Finset.sum_add_distrib,he,total] using hmod
  · intro i
    have hi := (Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hx.le
    have h₁ := (Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans he.le
    have h₂ : tail < d := Nat.mod_lt _ hd
    refine ⟨hi,?_⟩; dsimp [y,init]; split <;> omega
  · intro i j; have hh := hes i j
    dsimp [y]; push_cast; dsimp [s] at hh; linarith

/-- The reference class absorbs both inventory residues. A zero-price item is
put only on a minimum-price bundle, preserving the stronger zero deletion test. -/
theorem coin_and_item_residues (C Z : ℝ) (hC : 0 < C) (hZ : 0 ≤ Z)
    (b n s r k : ℕ) (hn : 0 < n) (hs : 0 < s) (hsn : s ≤ n) (hr : r < n) (hk : k < s)
    (hCZ : 0 < Z → C ≤ b * Z) (hZC : Z ≤ b * C) :
    ∃ c z : A → ℕ, (∑ a, c a) % n = r ∧ (∑ a, z a) % s = k ∧
      (∀ a, c a ≤ n+b ∧ z a ≤ n+b) ∧
      ∀ i j, let gap := C*c j + Z*z j - (C*c i + Z*z i)
        gap ≤ C ∧ (0 < Z ∨ 0 < z j → gap ≤ Z) := by
  classical
  by_cases hz : 0 < Z
  · by_cases h : C ≤ Z
    · obtain ⟨items,coins,hi,hc,hbound,hg⟩ := two_price_residue (A := A) Z C hC hZ b k n r hn hr hZC
      refine ⟨coins,items,hc,by rw [hi,Nat.mod_eq_of_lt hk],?_,?_⟩
      · intro a; obtain ⟨h1,h2⟩ := hbound a; omega
      · intro i j; have := hg i j; dsimp only; constructor
        · linarith
        · intro _; linarith
    · obtain ⟨coins,items,hc,hi,hbound,hg⟩ := two_price_residue (A := A) C Z hz hC.le b r s k hs hk (hCZ hz)
      refine ⟨coins,items,by rw [hc,Nat.mod_eq_of_lt hr],hi,?_,?_⟩
      · intro a; obtain ⟨h1,h2⟩ := hbound a; omega
      · intro i j; exact ⟨(hg i j).trans (le_of_not_ge h), fun _ => hg i j⟩
  · have heq : Z = 0 := le_antisymm (not_lt.mp hz) hZ
    subst Z
    obtain ⟨coins,hc,hfloor⟩ := equal_counts (A := A) r
    obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ coins Finset.univ_nonempty
    let items (j : A) := if j = a then k else 0
    refine ⟨coins,items,by rw [hc,Nat.mod_eq_of_lt hr],by simp [items,Nat.mod_eq_of_lt hk],?_,?_⟩
    · intro j; have hle := (Finset.single_le_sum (f := coins) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hc.le
      dsimp [items]; split <;> omega
    · intro i j; dsimp only; simp only [zero_mul,add_zero,lt_self_iff_false,false_or]
      constructor
      · have hi := hfloor i; have hj := hfloor j
        have hle : coins j ≤ coins i + 1 := by omega
        have hle' : (coins j : ℝ) ≤ coins i + 1 := by exact_mod_cast hle
        nlinarith [mul_le_mul_of_nonneg_left hle' hC.le]
      · intro hpos
        have hja : j = a := by by_contra hj; simp [items,hj] at hpos
        subst j
        have hle : (coins a : ℝ) ≤ coins i := by exact_mod_cast ha i (Finset.mem_univ _)
        linarith [mul_le_mul_of_nonneg_left hle hC.le]

end FairInventories
