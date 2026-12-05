import FairInventories.TwoAccounts
import FairInventories.SignedSlice
import FairInventories.MixedExchange
import FairInventories.MixedAdditions

namespace FairInventories.FixedType

variable {A G : Type*} [Fintype A] [Fintype G] [Nonempty A] [DecidableEq G]

/-- Deletions to protect before giving common g-rounds and positive-valuer z-rounds. -/
def Safe (v : A → G → ℝ) (g z : G) (x : A → G → ℕ) : Prop :=
  ∀ i j h, 0 < x j h ∨ h = g ∨ (h = z ∧ 0 < v j z) →
    util (v i) (x j) - v i h ≤ util (v i) (x i)

private theorem liftRounds {v : A → G → ℝ} {g z : G} {x : A → G → ℕ} (hv : ∀ i h, 0 ≤ v i h)
    (hx : Safe v g z x) (L : ℕ) :
    let R := fun a => if 0 < v a z then Pi.single z L else 0
    Safe v g z (fun a => x a + R a) := by
  classical
  let R (a : A) : G → ℕ := if 0 < v a z then Pi.single z L else 0
  change Safe v g z (fun a => x a + R a)
  have hr (a b) : util (v a) (R b) ≤ util (v a) (R a) := by
    by_cases ha : 0 < v a z
    · by_cases hb : 0 < v b z <;> simp [R,ha,hb,util_single] <;> positivity
    · have h0 : v a z = 0 := le_antisymm (not_lt.mp ha) (hv a z)
      by_cases hb : 0 < v b z <;> simp [R,ha,hb,util_single,h0]
  intro a b h hz
  have old : 0 < x b h ∨ h = g ∨ h = z ∧ 0 < v b z := by
    rcases hz with hpos | hg | h'
    · by_cases hx : 0 < x b h
      · exact Or.inl hx
      · have hh : 0 < R b h := by simpa [Nat.eq_zero_of_not_pos hx] using hpos
        by_cases hi : h = z <;> by_cases hb : 0 < v b z <;> simp_all [R,Pi.single_eq_of_ne]
    · exact Or.inr (Or.inl hg)
    · exact Or.inr (Or.inr h')
  rw [util_add,util_add]; linarith [hx a b h old,hr a b]

private theorem mod_balance (d q r : ℕ) (hd : 0 < d) (hr : r < d) :
    (q + ((r + (d-q%d)) % d)) % d = r := by
  rw [Nat.add_mod_mod]
  have := Nat.mod_add_div q d
  have := Nat.mod_lt q hd
  rw [show q + (r + (d-q%d)) = r + d*(q/d+1) by rw [Nat.mul_add_one]; omega,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]

theorem finish_residues (v : A → G → ℝ) (hv : ∀ i h, 0 ≤ v i h)
    (g z : G) (hne : g ≠ z) (F : G → ℕ) (B : Set A) (hb : B.Nonempty)
    (C Z : ℝ) (b : ℕ) (hC : 0 < C) (hZ : 0 ≤ Z) (hcZ : 0 < Z → C ≤ b*Z) (hzC : Z ≤ b*C)
    (hB : ∀ i ∈ B, v i g = C ∧ v i z = Z) (hcap : ∀ i, v i g ≤ 1 ∧ v i z ≤ 1)
    (hzpos : ∃ i, 0 < v i z)
    (x : A → G → ℕ) (hx : Safe v g z x)
    (heq : ∀ i ∈ B, ∀ j ∈ B, x i = x j)
    (honly : ∀ i ∈ B, ∀ h, 0 < x i h → h = g ∨ (h = z ∧ 0 < Z))
    (hfrom : ∀ i ∈ B, ∀ j ∉ B, util (v i) (x j) ≤ util (v i) (x i))
    (hto : ∀ i ∉ B, ∀ j ∈ B, 2*((Fintype.card A : ℝ)+b) ≤ util (v i) (x i) - util (v i) (x j))
    (hcost : (∑ i, x i z) + Fintype.card A*(Fintype.card A+b) ≤ F z)
    (hother : ∀ j, j ≠ g → j ≠ z → (∑ i, x i j) = F j)
    (r : G → Fin (Fintype.card A)) : ∃ y, NatCertificate v {g} F r y := by
  classical
  let n := Fintype.card A
  let s := (Finset.univ.filter fun a => 0 < v a z).card
  have hn : 0 < n := Fintype.card_pos
  have hs : 0 < s := by
    obtain ⟨a,ha⟩ := hzpos; exact Finset.card_pos.mpr ⟨a,by simp [ha]⟩
  have hsn : s ≤ n := Finset.card_le_univ _
  let : Nonempty B := hb.to_subtype
  let base (h : G) := ∑ a, x a h
  let rc := ((r g : ℕ) + (n-base g%n)) % n
  let rz := (F z - base z)%s
  obtain ⟨c,p,hc,hp,ha,hgap⟩ := coin_and_item_residues (A := B) C Z hC hZ b n s rc rz hn hs hsn
    (Nat.mod_lt _ hn) (Nat.mod_lt _ hs) hcZ hzC
  let lift (f : B → ℕ) (a : A) := if h : a ∈ B then f ⟨a,h⟩ else 0
  have sumlift (f : B → ℕ) : (∑ a, lift f a) = ∑ a, f a := by
    rw [← Finset.sum_subset (s₁ := B.toFinite.toFinset) (Finset.subset_univ _) (by
      intro j _ h; simp [lift,show j ∉ B by simpa using h])]
    rw [Finset.sum_subtype _ (fun j => B.toFinite.mem_toFinset)]
    apply Finset.sum_congr rfl; intro i _; simp [lift,i.property]
  let add (i : A) : G → ℕ := Pi.single g (lift c i) + Pi.single z (lift p i)
  let y (i : A) := x i + add i
  have vu (i j : A) : util (v i) (add j) = v i g * lift c j + v i z * lift p j := by
    simp [add,util_add,util_single]
  have nul (i : A) (hi : i ∉ B) : add i = 0 := by simp [add,lift,hi]
  have within (i j : B) : util (v i.val) (add j.val) = C*c j + Z*p j := by
    simp [vu,lift,i.property,j.property,(hB i i.property).1,(hB i i.property).2]
  have safe : Safe v g z y := by
    intro i j h hdel
    by_cases hi : i ∈ B
    · by_cases hj : j ∈ B
      · let ii : B := ⟨i,hi⟩
        let jj : B := ⟨j,hj⟩
        have hh := hgap ii jj
        have hu := hB i hi
        have test : h = g ∨ h = z ∧ (0 < Z ∨ 0 < p jj) := by
          rcases hdel with old | hg | ⟨rfl,hpositive⟩
          · by_cases orig : 0 < x j h
            · exact (honly j hj h orig).imp_right (fun h' => ⟨h'.1,Or.inl h'.2⟩)
            · by_cases hg : h = g
              · exact Or.inl hg
              · have hpos : 0 < add j h := by simpa [y,Nat.eq_zero_of_not_pos orig] using old
                by_cases hz : h = z
                · subst h; right; refine ⟨rfl,Or.inr ?_⟩
                  simpa [add,Pi.single_eq_of_ne hne.symm,lift,hj,jj] using hpos
                · simp [add,Pi.single_eq_of_ne hg,Pi.single_eq_of_ne hz] at hpos
          · exact Or.inl hg
          · exact Or.inr ⟨rfl,Or.inl ((hB j hj).2 ▸ hpositive)⟩
        rw [show y j = x j + add j from rfl,show y i = x i + add i from rfl,util_add (v i) (x j) (add j),util_add (v i) (x i) (add i),
          heq j hj i hi, within ii jj,within ii ii]
        rcases test with rfl | ⟨rfl,hz⟩
        · rw [hu.1]; linarith [hh.1]
        · rw [hu.2]; linarith [hh.2 hz]
      · have hh := hfrom i hi j hj
        have hnon : 0 ≤ util (v i) (add i) := Finset.sum_nonneg fun t _ => mul_nonneg (hv i t) (Nat.cast_nonneg _)
        simp only [y,util_add,nul j hj,util_zero,add_zero]; linarith [hv i h]
    · by_cases hj : j ∈ B
      · have hh := hto i hi j hj
        have h₁ : (lift c j : ℝ) ≤ (n:ℝ)+b := by simpa [lift,hj] using
              (show (c ⟨j,hj⟩ : ℝ) ≤ (n:ℝ)+b by exact_mod_cast (ha ⟨j,hj⟩).1)
        have h₂ : (lift p j : ℝ) ≤ (n:ℝ)+b := by simpa [lift,hj] using
              (show (p ⟨j,hj⟩ : ℝ) ≤ (n:ℝ)+b by exact_mod_cast (ha ⟨j,hj⟩).2)
        have hval : util (v i) (add j) ≤ 2*((n:ℝ)+b) := by
          rw [vu]; linarith [mul_le_mul_of_nonneg_right (hcap i).1 (Nat.cast_nonneg (lift c j)),
            mul_le_mul_of_nonneg_right (hcap i).2 (Nat.cast_nonneg (lift p j))]
        simp only [y,util_add,nul i hi,util_zero,add_zero]
        change 2*((n:ℝ)+b) ≤ _ at hh; linarith [hv i h]
      · simpa [y,nul j hj,nul i hi] using hx i j h (by simpa [y,nul j hj] using hdel)
  have hzc : (∑ i, y i z) = base z + ∑ j,p j := by simp [y,add,base,Pi.single_eq_of_ne hne.symm,Finset.sum_add_distrib,sumlift]
  have hgc : (∑ i, y i g) = base g + ∑ j,c j := by simp [y,add,base,Pi.single_eq_of_ne hne,Finset.sum_add_distrib,sumlift]
  have hge (h : G) (hg : h ≠ g) (hz : h ≠ z) : ∑ i,y i h = F h := by
    simp [y,add,Pi.single_eq_of_ne hg,Pi.single_eq_of_ne hz,hother _ hg hz]
  have hcard : Fintype.card B ≤ n := Fintype.card_subtype_le _
  have hres : ∑ j, p j ≤ n*(n+b) := calc
    _ ≤ ∑ _ : B, (n+b) := Finset.sum_le_sum fun j _ => (ha j).2
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (n+b) hcard
  have hle : (∑ i,y i z) ≤ F z := by rw [hzc]; change base z + n*(n+b) ≤ F z at hcost; omega
  let rem := F z - (∑ i,y i z)
  have div : s ∣ rem := by
    have h₁ : (∑ i,p i) ≡ F z - base z [MOD s] := hp
    have h₂ : (∑ i,p i) ≤ F z - base z := by rw [hzc] at hle; omega
    have h₃ := (Nat.modEq_iff_dvd' h₂).mp h₁
    simpa [rem,hzc,Nat.sub_sub] using h₃
  let L := rem / s
  let R (a : A) : G → ℕ := if 0 < v a z then Pi.single z L else 0
  let out (a : A) := y a + R a
  have hsafe : Safe v g z out := liftRounds hv safe L
  refine ⟨out,fun i j h hh => hsafe i j h (hh.imp_right (fun hh => Or.inl (Set.mem_singleton_iff.mp hh))),?_,?_⟩
  · intro h hh; obtain rfl := Set.mem_singleton_iff.mp hh
    have empty (a : A) : R a h = 0 := by by_cases hx : 0 < v a z <;> simp [R,hx,Pi.single_eq_of_ne hne]
    simp only [out,Pi.add_apply,empty,add_zero,hgc]
    change (base h + ∑ a,c a) % n = r h
    calc
      _ = (base h + (∑ a,c a) % n) % n := (Nat.add_mod_mod ..).symm
      _ = _ := by rw [hc]; exact mod_balance n (base h) (r h) hn (r h).isLt
  · intro h hh; have hg : h ≠ g := by simpa using hh
    by_cases hz : h = z
    · subst h
      have hh' : ∑ i,R i z = s * L := by simp [R,s,ite_apply,Finset.sum_ite,Finset.sum_const]
      simp only [out,Pi.add_apply,Finset.sum_add_distrib,hh']
      have hq := Nat.mul_div_cancel' div
      change s*L=rem at hq; rw [hq]; dsimp [rem]; omega
    · have empty (a : A) : R a h = 0 := by by_cases hx : 0 < v a z <;> simp [R,hx,Pi.single_eq_of_ne hz]
      simp only [out,Pi.add_apply,empty,add_zero,hge h hg hz]

end FairInventories.FixedType
