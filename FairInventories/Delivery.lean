import FairInventories.UnitCoin
import FairInventories.Unenvied

namespace FairInventories
namespace UnitCoin

variable {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]

/-- Transfer EFX through a physical reallocation that preserves each bundle's
value to each observer. For a bundle that can be envied, each new deletion is
covered by an old deletion of no greater value. -/
theorem efx_transfer {v : A → G → ℝ} (hv : ∀ i z, 0 ≤ v i z) {x y : A → G → ℕ}
    (he : EFX v x) (equal : ∀ i b, util (v i) (y b) = util (v i) (x b))
    (del : ∀ i b z, 0 < y b z → util (v i) (x i) < util (v i) (x b) →
      ∃ h, 0 < x b h ∧ v i h ≤ v i z) : EFX v y := by
  intro i b z hz
  rw [equal,equal]
  by_cases hh : util (v i) (x i) < util (v i) (x b)
  · obtain ⟨h,hpos,hle⟩ := del i b z hz hh
    linarith [he i b h hpos]
  · linarith [hv i z]

/-- Replace some of each agent's coins by prescribed physical packets of the
same integer value. Cheap pieces of a packet go to the unenvied bundle. -/
theorem deliver (v : A → G → ℝ) (hv : ∀ i z, 0 ≤ v i z) (g : G) (hc : ∀ i, v i g = 1)
    (F : G → ℕ) (V : ℕ) (x : A → G → ℕ) (hx : Complete x (stock F g V)) (he : EFX v x)
    (w : A) (hw : ∀ i, util (v i) (x w) ≤ util (v i) (x i)) (hpos : ∀ i, 0 < x i g)
    (b : A → G → ℕ) (p : A → ℕ) (hbg : ∀ i, b i g = 0)
    (hp : ∀ i a, util (v i) (b a) = p a) (hpay : ∀ a, p a ≤ x a g)
    (hden : ∀ a, a ≠ w → ∀ z, 0 < b a z → ∀ i, 1 ≤ v i z) :
    FeasibleEFX v (fun z => if z = g then V - ∑ a, p a else F z + ∑ a, b a z) := by
  classical
  let coins (a : A) := x a g - p a
  let y (a : A) := stock (x a + b a) g (coins a)
  have hval (i a : A) : util (v i) (y a) = util (v i) (x a) := by
    have hs : (∑ z ∈ Finset.univ.erase g, v i z * (y a z : ℝ)) =
        ∑ z ∈ Finset.univ.erase g, v i z * ((x a + b a) z : ℝ) := by
      apply Finset.sum_congr rfl
      intro z hz; simp [y,stock,Finset.ne_of_mem_erase hz]
    have h1 := util_parts (v i) (y a) g
    have h2 := util_parts (v i) (x a + b a) g
    rw [hs,show y a g = coins a by simp [y,stock],hc,one_mul] at h1
    rw [show (coins a : ℝ) = (x a g : ℝ) - p a by exact Nat.cast_sub (hpay a)] at h1
    rw [util_add,hp] at h2
    rw [show (x a + b a) g = x a g by simp [hbg],hc,one_mul] at h2
    linarith
  refine ⟨y,?_,efx_transfer hv he hval ?_⟩
  · intro z; by_cases hz : z = g
    · subst z
      have hsum := Finset.sum_tsub_distrib (s := Finset.univ) (f := fun i => x i g) (g := p)
        (fun a _ => hpay a)
      simpa [y,stock,coins,hx g] using hsum
    · simpa [y,stock,hz,Finset.sum_add_distrib] using congrArg (fun t : ℕ => t + ∑ a, b a z) (hx z)
  · intro i a z hz henvy
    have ha : a ≠ w := by rintro rfl; exact henvy.not_ge (hw i)
    by_cases hzg : z = g
    · subst z; exact ⟨g,hpos a,le_rfl⟩
    · by_cases hOld : 0 < x a z
      · exact ⟨z,hOld,le_rfl⟩
      · have hnew : 0 < b a z := by simpa [y,stock,hzg,Nat.eq_zero_of_not_pos hOld] using hz
        exact ⟨g,hpos a,(hc i) ▸ hden a ha z hnew i⟩

/-- Delivery on a growing integer-denomination face with a fixed pool of
rational-price packets. Only the stock of the physical unit must exceed the
displayed bound; the other growing stocks may be arbitrarily large. -/
theorem recover_from_tests [Nonempty A] (v : A → G → ℝ) (hv : ∀ i z, 0 ≤ v i z)
    (g : G) (hc : ∀ i, v i g = 1) (F packets : G → ℕ) (hFg : F g = 0)
    (hpg : packets g = 0) (P : ℕ) (hP : ∀ i, util (v i) packets = P)
    (m K : G → ℕ) (hKg : K g = 0)
    (hm : ∀ z, 0 < K z → 0 < m z ∧ ∀ i, v i z = m z)
    (W : ℝ) (hW0 : 0 ≤ W) (hW : ∀ i, util (v i) F ≤ W)
    (tests : ∀ r : Fin (Fintype.card A),
      FeasibleEFX v (stock F g (Fintype.card A * (⌊W+1⌋₊+1) + r)))
    (Gstock : ℕ) (hG : Fintype.card A * (P + Fintype.card A * ∑ z, m z + ⌊W+1⌋₊ + 1) ≤ Gstock) :
    FeasibleEFX v (stock (F + packets + K) g Gstock) := by
  classical
  let n := Fintype.card A
  have hn : 0 < n := Fintype.card_pos
  let floorB (z : G) := K z / n
  let tailB (z : G) := K z % n
  let common := ∑ z, m z * floorB z
  let tail := ∑ z, m z * tailB z
  let extra := tail + P
  let V := Gstock + n*common + extra
  have ht : tail ≤ n * ∑ z, m z := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro z _
    rw [Nat.mul_comm n]
    exact Nat.mul_le_mul_left _ (Nat.mod_lt _ hn).le
  have hbudget : n*(extra + ⌊W+1⌋₊ + 1) ≤ Gstock := by
    apply le_trans _ hG
    apply Nat.mul_le_mul_left
    change tail + P + ⌊W+1⌋₊ + 1 ≤ P + n * (∑ z, m z) + ⌊W+1⌋₊ + 1
    omega
  have hK0 : n*(⌊W+1⌋₊+1) ≤ V := by
    apply le_trans _ (hbudget.trans (show Gstock ≤ V by dsimp [V]; omega))
    exact Nat.mul_le_mul_left _ (by omega)
  have hsol := (periodic_residue v F g V hv hc W hW0 hW hK0).mpr
    (tests ⟨V%n, Nat.mod_lt _ hn⟩)
  obtain ⟨x,hx,he,w,hw⟩ := exists_unenvied_efx hsol
  have has := all_hold_coin hx he hv hc hW0 hW hK0
  let b (a : A) := floorB + if a = w then tailB + packets else 0
  let pay (a : A) := common + if a = w then extra else 0
  have hcalc (u : G → ℕ) (h : ∀ z, K z = 0 → u z = 0) (i) :
      util (v i) u = (∑ z, m z * u z : ℕ) := by
    unfold util; rw [Nat.cast_sum]
    apply Finset.sum_congr rfl; intro z _
    by_cases hz : K z = 0
    · simp [h z hz]
    · simp [(hm z (Nat.pos_of_ne_zero hz)).2 i]
  have hcval (i) : util (v i) floorB = common := hcalc floorB (by intro z hz; simp [floorB,hz]) i
  have htval (i) : util (v i) tailB = tail := hcalc tailB (by intro z hz; simp [tailB,hz]) i
  have bval (i a) : util (v i) (b a) = pay a := by
    by_cases hh : a = w <;> simp [b,pay,hh,util_add,hcval,htval,hP,extra]
  have hpay (a : A) : pay a ≤ x a g := by
    have range (j : A) : x j g ≤ x a g + ⌊W+1⌋₊ := by
      have hh := coin_range hx he hv hc hW0 hW a j
      by_cases hle : x j g ≤ x a g
      · omega
      · have hh' : ((x j g - x a g : ℕ) : ℝ) ≤ W + 1 := by
          rw [Nat.cast_sub (by omega)]; linarith
        have hh'' := (Nat.le_floor_iff (by linarith : 0 ≤ W+1)).mpr hh'
        omega
    have hsum : V ≤ n * (x a g + ⌊W+1⌋₊) := calc
      V = ∑ a, x a g := by simpa [stock] using (hx g).symm
      _ ≤ ∑ _ : A, (x a g + ⌊W+1⌋₊) := Finset.sum_le_sum fun j _ => range j
      _ = _ := by simp [n]
    have hle : common + extra + ⌊W+1⌋₊ ≤ x a g + ⌊W+1⌋₊ := by
      apply Nat.le_of_mul_le_mul_left _ hn
      calc
        n * (common + extra + ⌊W+1⌋₊) ≤ n*common + n*(extra+⌊W+1⌋₊+1) := by ring_nf; omega
        _ ≤ V := by dsimp [V]; omega
        _ ≤ _ := hsum
    have hh : common + extra ≤ x a g := Nat.le_of_add_le_add_right hle
    by_cases ha : a = w
    · simpa only [pay,ite_eq_left ha] using hh
    · simpa only [pay,ite_eq_right ha,Nat.add_zero] using (Nat.le_add_right common extra).trans hh
  have hdel := deliver v hv g hc F V x hx he w hw has b pay
    (by intro a; by_cases hh : a = w <;> simp [b,hh,floorB,tailB,hKg,hpg])
    bval hpay (by
      intro a ha z hz i
      have hkz : K z ≠ 0 := by rintro hh; simp [b,ha,floorB,hh] at hz
      obtain ⟨hmp,hvi⟩ := hm z (Nat.pos_of_ne_zero hkz)
      rw [hvi i]; exact_mod_cast (show 1 ≤ m z from hmp))
  have sumPay : ∑ a, pay a = n*common+extra := by simp [pay,n,Finset.sum_add_distrib]
  convert hdel using 1
  ext z; by_cases hz : z = g
  · subst z; simp [stock,V,sumPay]; omega
  · have sumB : (∑ a, b a z) = K z + packets z := by
      have hsum : (∑ a, b a z) = n*(K z/n) + (K z%n + packets z) := by
        simp [b,floorB,tailB,ite_apply,Finset.sum_add_distrib,n]
      rw [hsum]
      have := Nat.mod_add_div (K z) n
      omega
    simp [stock,hz,sumB]; omega

end UnitCoin
end FairInventories
