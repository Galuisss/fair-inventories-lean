import FairInventories.Localization
import FairInventories.CoinCompression
import FairInventories.Delivery

namespace FairInventories
namespace UnitTests

variable {A G : Type*} [Fintype A] [Fintype G] [Nonempty A]

def Divides (v : A → G → ℝ) (u z : G) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ a, v a z = m * v a u

def CommonMultiple (v : A → G → ℝ) (u z : G) (q : ℕ) : Prop :=
  0 < q ∧ ∃ p : ℕ, 0 < p ∧ ∀ a, (q : ℝ) * v a z = p * v a u

def Commensurate (v : A → G → ℝ) (u z : G) := ∃ q, CommonMultiple v u z q

noncomputable def den (v : A → G → ℝ) (u z : G) : ℕ := by
  classical exact if h : Commensurate v u z then Nat.find h else 0

theorem den_spec {v : A → G → ℝ} {u z : G} (h : Commensurate v u z) :
    CommonMultiple v u z (den v u z) := by classical simpa [den,h] using Nat.find_spec h

theorem Divides.commensurate {v : A → G → ℝ} {u z : G} (h : Divides v u z) : Commensurate v u z := by
  obtain ⟨m,hm,he⟩ := h; exact ⟨1,one_pos,m,hm,fun a => by simpa using he a⟩

theorem div_refl (v : A → G → ℝ) (z : G) : Divides v z z :=
  ⟨1,one_pos,fun _ => by simp⟩

theorem Divides.trans {v : A → G → ℝ} {u z c : G} (h : Divides v u z) (hc : Divides v z c) :
    Divides v u c := by
  obtain ⟨m,hm,he⟩ := h; obtain ⟨p,hp,he'⟩ := hc
  exact ⟨p*m,Nat.mul_pos hp hm,fun a => by rw [he' a,he a,Nat.cast_mul,mul_assoc]⟩

theorem den_eq_one_of_divides {v : A → G → ℝ} {u z : G} (h : Divides v u z) :
    den v u z = 1 := by
  classical
  have he := h.commensurate
  have hlo := (den_spec he).1
  obtain ⟨m,hm,hh⟩ := h
  have hq : CommonMultiple v u z 1 := ⟨one_pos,m,hm,fun a => by simpa using hh a⟩
  have hhi : den v u z ≤ 1 := by simpa [den,he] using (Nat.find_min' he hq)
  omega

theorem comm_symm {v : A → G → ℝ} {u z : G} (h : Commensurate v u z) : Commensurate v z u := by
  obtain ⟨q,hq,p,hp,h⟩ := h; exact ⟨p,hp,q,hq,fun a => (h a).symm⟩

theorem comm_trans {v : A → G → ℝ} {u z t : G} (h : Commensurate v u z)
    (h' : Commensurate v z t) : Commensurate v u t := by
  obtain ⟨q,hq,p,hp,h⟩ := h
  obtain ⟨r,hr,s,hs,h'⟩ := h'
  refine ⟨q*r,Nat.mul_pos hq hr,p*s,Nat.mul_pos hp hs,?_⟩
  intro a; push_cast
  calc (q : ℝ) * r * v a t = q * (r * v a t) := by ring
       _ = q * (s * v a z) := by rw [h' a]
       _ = s * (q * v a z) := by ring
       _ = s * (p * v a u) := by rw [h a]
       _ = _ := by ring

/-- Outside this bound, a failing stock with many copies of c can only have other
large coordinates in its rational proportionality class. -/
def OutsideBound (v : A → G → ℝ) (c : G) (D : ℕ) : Prop :=
  ∃ L : ℕ, ∀ k, L ≤ k c → ¬ FeasibleEFX v k → ∀ z, ¬ Commensurate v c z → k z < D

theorem exists_outside_bound (v : A → G → ℝ) (hv : ∀ a z, 0 ≤ v a z)
    (live : ∀ z, ∃ a, 0 < v a z) (mixed : ∀ z, MixedColumn v z → Sufficient (FeasibleEFX v) {z})
    (c : G) : ∃ D, OutsideBound v c D := by
  classical
  let Q (J : Set G) := ∀ i ∈ J, ∀ j ∈ J, Commensurate v i j
  obtain ⟨L,hL⟩ := bounded_outside_of_slice (FeasibleEFX v) Q (by
    intro k J hs hf i hi j hj
    obtain ⟨g,_,_,h⟩ := localization_of_mixed_sufficiency v hv live mixed k J ⟨i,hi⟩ hs hf
    exact comm_trans (comm_symm (Divides.commensurate (h i hi))) (Divides.commensurate (h j hj)))
  refine ⟨L+1,L+1,?_⟩
  intro k hc hf z hnc
  obtain ⟨J,hQ,hJ⟩ := hL k hf
  have hcJ : c ∈ J := by by_contra hh; have := hJ c hh; omega
  have hzo : z ∉ J := fun hh => hnc (hQ c hcJ z hh)
  exact Nat.lt_succ_of_le (hJ z hzo)

noncomputable def inUnits (v : A → G → ℝ) (u : G) (a : A) (z : G) := (v a u)⁻¹ * v a z

noncomputable def maxValue (v : A → G → ℝ) (F : G → ℕ) :=
  Finset.univ.sup' Finset.univ_nonempty (fun a => util (v a) F)

theorem le_maxValue (v : A → G → ℝ) (F : G → ℕ) (a : A) : util (v a) F ≤ maxValue v F :=
  Finset.le_sup' (fun i => util (v i) F) (Finset.mem_univ a)

noncomputable def stockLimit (D : ℕ) (v : A → G → ℝ) (g z : G) : ℕ := by
  classical exact if Commensurate v g z then den v g z else D

def Pass (v : A → G → ℝ) [DecidableEq G] (D : ℕ) (g : G) : Prop :=
  ∀ F : G → ℕ, (∀ z, F z < stockLimit D v g z) → ∀ r : Fin (Fintype.card A),
    FeasibleEFX (inUnits v g) (UnitCoin.stock F g
      (Fintype.card A * (⌊maxValue (inUnits v g) F + 1⌋₊ + 1) + r))

theorem zero_at_integer_type {v : A → G → ℝ} {g z : G} (h : Divides v g z) {D : ℕ} {F : G → ℕ}
    (hf : ∀ z, F z < stockLimit D v g z) : F z = 0 := by
  have := hf z
  simp [stockLimit,h.commensurate,den_eq_one_of_divides h] at this
  omega

theorem inUnits_feasible {v : A → G → ℝ} {g : G} (hg : ∀ a, 0 < v a g) (k : G → ℕ) :
    FeasibleEFX (inUnits v g) k ↔ FeasibleEFX v k :=
  feasibleEFX_rescale v _ (fun a => inv_pos.mpr (hg a)) k

theorem inUnits_one {v : A → G → ℝ} {g : G} (hg : ∀ a, 0 < v a g) (a : A) :
    inUnits v g a g = 1 := inv_mul_cancel₀ (hg a).ne'

theorem rational_price {v : A → G → ℝ} {g z : G} (hg : ∀ i, 0 < v i g) (h : Commensurate v g z) :
    ∃ p : ℕ, 0 < p ∧ ∀ i, inUnits v g i z * den v g z = p := by
  obtain ⟨_,p,hp,he⟩ := den_spec h
  refine ⟨p,hp,?_⟩; intro i; unfold inUnits
  calc (v i g)⁻¹ * v i z * ↑(den v g z) = (v i g)⁻¹ * ((den v g z : ℝ) * v i z) := by ring
       _ = _ := by rw [he i]; field_simp [(hg i).ne']

theorem failed_test_amplifies [DecidableEq G] (v : A → G → ℝ) (hv : ∀ a z, 0 ≤ v a z)
    (g : G) (hg : ∀ a, 0 < v a g) (D : ℕ) (h : ¬ Pass v D g)
    (H : Finset G) (hH : ∀ z ∈ H, Divides v g z) :
    ∃ F : G → ℕ, ∀ L : ℕ, ∃ k, ¬ FeasibleEFX v k ∧
      (∀ z ∈ insert g H, L ≤ k z) ∧ ∀ z ∉ insert g H, k z = F z := by
  classical
  unfold Pass at h
  push Not at h
  obtain ⟨F,hF,r,hfail⟩ := h
  let C := insert g H
  have divs (z) (hz : z ∈ C) : Divides v g z := by
    rcases Finset.mem_insert.mp hz with he | h
    · subst z; exact div_refl _ _
    · exact hH _ h
  have ex (z : G) : ∃ m : ℕ, z ∈ C → 0 < m ∧ ∀ a, v a z = m * v a g := by
    by_cases hz : z ∈ C
    · obtain ⟨m,hm⟩ := divs z hz; exact ⟨m,fun _ => hm⟩
    · exact ⟨0,fun h => (hz h).elim⟩
  choose m hprice using ex
  have hc : g ∈ C := Finset.mem_insert_self _ _
  have hp (i z) (hz : z ∈ C) : inUnits v g i z = m z := by
    unfold inUnits; rw [(hprice z hz).2 i]; field_simp [(hg i).ne']
  let i₀ : A := Classical.arbitrary A
  have hm1 : m g = 1 := by
    have hh := hp i₀ g hc; rw [inUnits_one hg] at hh; exact_mod_cast hh.symm
  have hu (i z) : 0 ≤ inUnits v g i z := mul_nonneg (inv_pos.mpr (hg i)).le (hv i z)
  have Wpos : 0 ≤ maxValue (inUnits v g) F :=
    (Finset.sum_nonneg (s := Finset.univ) (f := fun z => inUnits v g i₀ z * F z)
      (fun z _ => mul_nonneg (hu i₀ z) (Nat.cast_nonneg _))).trans (le_maxValue _ _ i₀)
  have bad := UnitCoin.amplify_failure C m g hc hm1 (inUnits v g) hu hp F
    (fun z hz => zero_at_integer_type (divs z hz) hF) _ Wpos (le_maxValue _ _) r hfail
  refine ⟨F,?_⟩; intro L; obtain ⟨k,hk,ha,ho⟩ := bad L
  exact ⟨k,fun hh => hk ((inUnits_feasible hg k).mpr hh),ha,ho⟩

theorem passes_of_sufficient [DecidableEq G] (v : A → G → ℝ) (hv : ∀ a z, 0 ≤ v a z)
    (c g : G) (hc : ∀ a, 0 < v a c) (hdiv : Divides v g c)
    (hs : Sufficient (FeasibleEFX v) {c}) (D : ℕ) : Pass v D g := by
  classical
  by_contra hn
  obtain ⟨m,hm,he⟩ := hdiv
  have hg (a : A) : 0 < v a g := by
    have hh := hc a; rw [he a] at hh
    exact pos_of_mul_pos_right hh (Nat.cast_nonneg _)
  obtain ⟨F,hF⟩ := failed_test_amplifies v hv g hg D hn {c} (by simpa using
    (show Divides v g c from ⟨m,hm,he⟩))
  obtain ⟨M,hM⟩ := hs
  obtain ⟨k,hk,hkc,_⟩ := hF M
  exact hk (hM _ (by simpa using hkc c (by simp)))

/-- Theorem 4.4, for any outside bound valid on the specified coin. A failed
test or a passed family concerns actual physical units and bounded remainders. -/
theorem singleton_test_iff [DecidableEq G] (v : A → G → ℝ) (hv : ∀ a z, 0 ≤ v a z)
    (c : G) (hc : ∀ i, 0 < v i c) (D : ℕ) (hD : OutsideBound v c D)
    (loc : ∀ k J, J.Nonempty → OnSlice k J → (∀ n, ¬ FeasibleEFX v (k n)) → ∃ g ∈ J, PhysicalUnit v J g) :
    Sufficient (FeasibleEFX v) {c} ↔ ∀ g, Divides v g c → Pass v D g := by
  classical
  refine ⟨fun hs g hdiv => passes_of_sufficient v hv c g hc hdiv hs D,?_⟩
  intro tests
  by_contra hn
  obtain ⟨k,J,hs,hcJ',hfail⟩ := (not_sufficient_iff_slice _ _).mp hn
  have hcJ : c ∈ J := hcJ' (Set.mem_singleton _)
  obtain ⟨g,hgJ,hg,hgall⟩ := loc k J ⟨c,hcJ⟩ hs hfail
  have hgc : Divides v g c := hgall c hcJ
  let v' := inUnits v g
  have hpos (i z) : 0 ≤ v' i z := mul_nonneg (inv_pos.mpr (hg i)).le (hv i z)
  have hone (i) : v' i g = 1 := inUnits_one hg i
  have commJ (z) (hz : z ∈ J) : Commensurate v g z := Divides.commensurate (hgall z hz)
  obtain ⟨L, hL⟩ := hD
  obtain ⟨t,ht⟩ := hs.1 c hcJ L
  have hout (z) (hz : ¬ Commensurate v g z) : k 0 z < D := by
    have hnot : z ∉ J := fun h => hz (commJ z h)
    have hh := hL (k t) (ht t le_rfl) (hfail t) z (fun h => hz (comm_trans hgc.commensurate h))
    rwa [hs.2 z hnot t] at hh
  let q := den v g
  let fixed (z : G) := if z ∈ J then 0 else k 0 z
  let F (z : G) := if Commensurate v g z then fixed z % q z else fixed z
  let packets (z : G) := if Commensurate v g z then q z * (fixed z / q z) else 0
  have pack_tot (z) : F z + packets z = fixed z := by
    by_cases h : Commensurate v g z <;> simp [F,packets,h,Nat.mod_add_div]
  have fzero (z) (hz : z ∈ J) : F z = 0 := by simp [F,fixed,hz]
  have pzero (z) (hz : z ∈ J) : packets z = 0 := by simp [packets,fixed,hz]
  have admiss (z) : F z < stockLimit D v g z := by
    by_cases h : Commensurate v g z
    · simpa [F,stockLimit,h,q] using Nat.mod_lt (fixed z) (den_spec h).1
    · simpa [F,fixed,stockLimit,h,show z ∉ J from fun hz => h (commJ _ hz)] using hout z h
  have nums (z : G) : ∃ p : ℕ, Commensurate v g z → ∀ i, v' i z * q z = p := by
    by_cases h : Commensurate v g z
    · obtain ⟨p,_,hp⟩ := rational_price hg h; exact ⟨p,fun _ => hp⟩
    · exact ⟨0,fun hh => (h hh).elim⟩
  choose p hp using nums
  let P := ∑ z, if Commensurate v g z then p z * (fixed z / q z) else 0
  have hP (i) : util (v' i) packets = P := by
    unfold P util; rw [Nat.cast_sum]
    apply Finset.sum_congr rfl; intro z _
    by_cases hz : Commensurate v g z
    · simp [packets,hz,← mul_assoc,hp z hz i]
    · simp [packets,hz]
  have dex (z : G) : ∃ m : ℕ, z ∈ J → 0 < m ∧ ∀ a, v a z = m * v a g := by
    by_cases h : z ∈ J
    · obtain ⟨m,hh⟩ := hgall z h; exact ⟨m,fun _ => hh⟩
    · exact ⟨0,fun hh => (h hh).elim⟩
  choose m hm using dex
  let W := maxValue v' F
  let i₀ : A := Classical.arbitrary A
  have hW : 0 ≤ W := (Finset.sum_nonneg (s := Finset.univ)
    (f := fun z => v' i₀ z * F z) (fun z _ => mul_nonneg (hpos _ _) (Nat.cast_nonneg _))).trans
    (le_maxValue _ _ i₀)
  obtain ⟨n,hn⟩ := hs.1 g hgJ (Fintype.card A * (P+Fintype.card A*(∑ z,m z)+⌊W+1⌋₊+1))
  let K (z : G) := if z ∈ J ∧ z ≠ g then k n z else 0
  have hprice (z) (hz : 0 < K z) : 0 < m z ∧ ∀ i, v' i z = m z := by
    have hj : z ∈ J := by by_contra hh; simp [K,hh] at hz
    refine ⟨(hm z hj).1,?_⟩
    intro i; change (v i g)⁻¹ * v i z = _
    rw [(hm z hj).2 i]; field_simp [(hg i).ne']
  have h := UnitCoin.recover_from_tests v' hpos g hone F packets (fzero _ hgJ) (pzero _ hgJ)
    P hP m K (by simp [K]) hprice W hW (le_maxValue _ _) (tests g hgc F admiss) (k n g) (hn n le_rfl)
  apply hfail n
  apply (inUnits_feasible hg _).mp
  convert h using 1
  ext z
  by_cases hzg : z = g
  · subst z; simp [UnitCoin.stock]
  · simp only [UnitCoin.stock,Function.update_of_ne hzg,Pi.add_apply,pack_tot]
    by_cases hz : z ∈ J
    · simp [fixed,K,hz,hzg]
    · simpa [fixed,K,hz] using hs.2 z hz n

/-- Theorem 4.5 for any nonempty set of live types: test precisely the
full-support physical units which divide every selected column. -/
theorem prescribed_set_iff [DecidableEq G] (v : A → G → ℝ) (hv : ∀ a z, 0 ≤ v a z)
    (live : ∀ z, ∃ a, 0 < v a z)
    (mixed : ∀ z, MixedColumn v z → Sufficient (FeasibleEFX v) {z})
    (H : Finset G) (hne : H.Nonempty) :
    Sufficient (FeasibleEFX v) H ↔ ∀ g, (∀ i, 0 < v i g) → (∀ z ∈ H, Divides v g z) →
      Sufficient (FeasibleEFX v) {g} := by
  classical
  have loc := localization_of_mixed_sufficiency v hv live mixed
  constructor
  · intro hH g hg hdiv
    by_contra hn
    obtain ⟨D,hD⟩ := exists_outside_bound v hv live mixed g
    rw [singleton_test_iff v hv g hg D hD loc] at hn
    push Not at hn
    obtain ⟨u,hu,hp⟩ := hn
    have hunit (i) : 0 < v i u := by
      obtain ⟨m,_,he⟩ := hu
      have hpos := hg i
      rw [he] at hpos
      exact pos_of_mul_pos_right hpos (Nat.cast_nonneg _)
    obtain ⟨F,hbad⟩ := failed_test_amplifies v hv u hunit D hp H (fun z hz => hu.trans (hdiv z hz))
    obtain ⟨M,hm⟩ := hH
    obtain ⟨k,hfail,hlarge,_⟩ := hbad M
    exact hfail (hm k fun z hz => hlarge z (Finset.mem_insert_of_mem hz))
  · intro hall
    by_contra hn
    obtain ⟨k,J,hs,hHJ,hfail⟩ := (not_sufficient_iff_slice _ _).mp hn
    obtain ⟨g,hgJ,hg,hdiv⟩ := loc k J (hne.to_set.mono hHJ) hs hfail
    obtain ⟨M,hM⟩ := hall g hg (fun z hz => hdiv z (hHJ hz))
    obtain ⟨n,hn⟩ := hs.1 g hgJ M
    exact hfail n (hM (k n) (by simpa using hn n le_rfl))

end UnitTests
end FairInventories
