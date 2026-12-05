import FairInventories.StableLattice
import FairInventories.FullSettlement

namespace FairInventories.FullSupport

variable {A C G : Type*} [Fintype A] [Fintype C] [Fintype G] [DecidableEq C] [DecidableEq G]

noncomputable def paymentAdjustment (f : A → C) (pay : C → G) (H : ℤ) (q : A → ℤ)
    (shift : C → ℤ) (trade : A → G → ℤ) (i : A) : G → ℤ :=
  trade i + Pi.single (pay (f i)) (q i-H-(∑ z,trade i z)+shift (f i))

theorem adjustment_total (f : A → C) (pay : C → G) (H : ℤ) (q : A → ℤ)
    (shift : C → ℤ) (trade : A → G → ℤ) (released : C → G → ℤ) (tail : C → ℤ)
    (htrade : ∀ c z, (∑ i ∈ Finset.univ.filter (fun i => f i = c),trade i z) = -released c z)
    (hpayment : ∀ c,
      (∑ i ∈ Finset.univ.filter (fun i => f i = c),
        (q i-(∑ z,trade i z)+shift c))+tail c =
      ((Finset.univ.filter (fun i => f i = c)).card : ℤ)*H) (z : G) :
    (∑ i,paymentAdjustment f pay H q shift trade i z) =
      -(∑ c,released c z) - ∑ c ∈ Finset.univ.filter (fun c => pay c = z),tail c := by
  classical
  let S (c : C) := Finset.univ.filter (fun i : A => f i = c)
  have eqf c {i : A} (hi : i ∈ S c) : f i = c := (Finset.mem_filter.mp hi).2
  have classSum (c : C) :
      ∑ i ∈ S c, ((q i-H-(∑ z,trade i z)+shift c)) = -tail c := by
    have hh := hpayment c
    change (∑ i ∈ S c, (q i-(∑ z,trade i z)+shift c))+tail c = (S c).card*H at hh
    have heq : (∑ i ∈ S c, (q i-H-(∑ z,trade i z)+shift c)) =
        (∑ i ∈ S c, (q i-(∑ z,trade i z)+shift c))-(S c).card*H := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
      ring
    rw [heq]; linarith
  have cash (c : C) : (∑ i ∈ S c,
      (Pi.single (pay (f i)) (q i-H-(∑ z,trade i z)+shift (f i)) : G → ℤ) z) =
      if pay c = z then -tail c else 0 := by
    calc
      _ = ∑ i ∈ S c, if z = pay c then (q i-H-(∑ z,trade i z)+shift c) else 0 := by
        apply Finset.sum_congr rfl; intro i hi
        rw [eqf c hi]; simp [Pi.single_apply]
      _ = _ := by
        by_cases hz : pay c = z
        · simp [hz,classSum]
        · simp [hz,Ne.symm hz]
  simp only [paymentAdjustment,Pi.add_apply,Finset.sum_add_distrib]
  rw [← Finset.sum_fiberwise Finset.univ f (fun i => trade i z)]
  rw [← Finset.sum_fiberwise Finset.univ f (fun i =>
    (Pi.single (pay (f i)) (q i-H-(∑ z,trade i z)+shift (f i)) : G → ℤ) z)]
  simp only [htrade,Finset.sum_neg_distrib]
  change -(∑ c,released c z)+(∑ c,_) = _
  simp only [show ∀ c, (∑ i ∈ Finset.univ.filter (fun i => f i = c),
    (Pi.single (pay (f i)) (q i-H-(∑ z,trade i z)+shift (f i)) : G → ℤ) z) =
      if pay c = z then -tail c else 0 from cash]
  rw [← Finset.sum_filter,Finset.sum_neg_distrib]
  ring

/-- Assemble the actual signed bundle, then use coordinate nonnegativity to
recover the natural allocation without changing a utility or deletion test. -/
theorem final_stock (v : A → G → ℝ) (c : G) (base awards purchases : A → G → ℕ)
    (correction : A → G → ℤ) (cash : A → ℕ) (k₀ F released : G → ℕ) (K : ℕ)
    (hb : Complete base k₀) (ha : Complete awards F) (hp : Complete purchases released)
    (hcor : ∀ z,(∑ i,correction i z)=-(released z:ℤ))
    (hc : ∑ i,cash i = K)
    (hn : ∀ i z,0 ≤ (base i z:ℤ)+awards i z+purchases i z+correction i z+
      (Pi.single c (cash i:ℤ):G→ℤ) z)
    (he : ∀ i j z,
      0 < (base j z:ℤ)+awards j z+purchases j z+correction j z+(Pi.single c (cash j:ℤ):G→ℤ) z →
      StableEF.intUtil (v i) (fun h => (base j h:ℤ)+awards j h+purchases j h+correction j h+
        (Pi.single c (cash j:ℤ):G→ℤ) h)-v i z ≤
      StableEF.intUtil (v i) (fun h => (base i h:ℤ)+awards i h+purchases i h+correction i h+
        (Pi.single c (cash i:ℤ):G→ℤ) h)) :
    FeasibleEFX v (k₀+F+Pi.single c K) := by
  classical
  let X (i : A) (z : G) : ℤ := (base i z:ℤ)+awards i z+purchases i z+correction i z+
    (Pi.single c (cash i:ℤ):G→ℤ) z
  let Y (i : A) (z : G) := (X i z).toNat
  have hY (i z) : (Y i z:ℤ)=X i z := Int.toNat_of_nonneg (hn i z)
  have vals (i j) : util (v i) (Y j) = StableEF.intUtil (v i) (X j) := by
    rw [← StableEF.intUtil_natCast]; exact congrArg _ (funext (hY j))
  refine ⟨Y,?_,?_⟩
  · intro z
    have tot : (∑ i,X i z) = (k₀ z:ℤ)+F z+(Pi.single c (K:ℤ):G→ℤ) z := by
      simp only [X,Finset.sum_add_distrib,hcor]
      have hb' : (∑ i,(base i z:ℤ))=k₀ z := by exact_mod_cast hb z
      have ha' : (∑ i,(awards i z:ℤ))=F z := by exact_mod_cast ha z
      have hp' : (∑ i,(purchases i z:ℤ))=released z := by exact_mod_cast hp z
      rw [hb',ha',hp']
      have hcash : (∑ i,(Pi.single c (cash i:ℤ):G→ℤ) z) = (Pi.single c (K:ℤ):G→ℤ) z := by
        by_cases hz : z = c
        · simp [hz,← Nat.cast_sum,hc]
        · simp [Pi.single_eq_of_ne hz]
      rw [hcash]; ring
    have castTot : ((∑ i,Y i z:ℕ):ℤ)=((k₀+F+(Pi.single c K : G → ℕ)) z:ℕ) := by
      simpa only [Nat.cast_sum,hY,Pi.add_apply,Nat.cast_add,Pi.single_apply,apply_ite,Int.cast_ofNat,Int.ofNat_zero] using tot
    exact_mod_cast castTot
  · intro i j z hz
    rw [vals,vals]; apply he
    change 0 < X j z; rw [← hY]; exact_mod_cast hz

end FairInventories.FullSupport
