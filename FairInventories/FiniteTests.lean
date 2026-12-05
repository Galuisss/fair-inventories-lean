import FairInventories.FieldRule
import FairInventories.UnitTests

namespace FairInventories.Effective

open UnitTests EffectiveBasis

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
variable {n t : ℕ} [NeZero n]

def chosenPrice (v : Fin n → Fin t → K) (g z : Fin t) := v 0 z / v 0 g

def rationalColumn (r : RecognizesRat K) (v : Fin n → Fin t → K) (g z : Fin t) : Bool :=
  match r.value (chosenPrice v g z) with
  | none => false
  | some q => decide (0 < q ∧ ∀ i, v i z = (q:K)*v i g)

theorem rationalColumn_spec (e : K →+* ℝ) (r : RecognizesRat K) (v : Fin n → Fin t → K) (g z : Fin t)
    (hg : 0 < v 0 g) :
    rationalColumn r v g z ↔ Commensurate (fun i z => e (v i z)) g z := by
  constructor
  · intro h; unfold rationalColumn at h
    split at h
    · simp at h
    · rename_i q hq
      obtain ⟨hp,hh⟩ := of_decide_eq_true h
      refine ⟨q.den,q.den_pos,q.num.toNat,by have := Rat.num_pos.mpr hp; omega,?_⟩
      intro i
      have hnum : ((q.num.toNat : ℕ):ℝ) = q.num := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.mpr hp).le
      change (q.den : ℝ) * e (v i z) = q.num.toNat * e (v i g)
      rw [hh i,map_mul,map_ratCast,hnum,Rat.cast_def]; field_simp [show (q.den:ℝ) ≠ 0 by exact_mod_cast q.den_nz]
  · rintro ⟨d,hd,m,hm,hh⟩
    have hd' : (d : K) ≠ 0 := by exact_mod_cast hd.ne'
    have hv (i) : (d : K) * v i z = m*v i g := e.injective (by simpa using hh i)
    let q : ℚ := (m : ℚ)/d
    have hq : (q : K) = chosenPrice v g z := by
      dsimp [q,chosenPrice]; push_cast; field_simp [hg.ne']; linear_combination -(hv 0)
    rw [rationalColumn,(r.spec _ q).mpr hq]
    apply decide_eq_true
    refine ⟨div_pos (by exact_mod_cast hm) (by exact_mod_cast hd),?_⟩
    intro i; dsimp [q]; push_cast; field_simp; linear_combination hv i

def hasNumerator (v : Fin n → Fin t → K) (g z : Fin t) (q : ℕ) : Prop :=
  let p := ⌊(q : K)*chosenPrice v g z⌋₊
  0 < q ∧ 0 < p ∧ ∀ i, q*v i z = p*v i g

instance (v : Fin n → Fin t → K) (g z : Fin t) (q : ℕ) : Decidable (hasNumerator v g z q) := by
  unfold hasNumerator; infer_instance

theorem hasNumerator_spec (e : K →+* ℝ) (v : Fin n → Fin t → K) (g z : Fin t)
    (hg : 0 < v 0 g) (q : ℕ) :
    hasNumerator v g z q ↔ CommonMultiple (fun i z => e (v i z)) g z q := by
  constructor
  · rintro ⟨hq,hp,hh⟩
    exact ⟨hq,_,hp,fun i => by simpa using congrArg e (hh i)⟩
  · rintro ⟨hq,p,hp,hh⟩
    have he (i) : (q : K)*v i z = p*v i g := e.injective (by simpa using hh i)
    have hc : (q : K)*chosenPrice v g z = p := by
      dsimp [chosenPrice]; rw [← mul_div_assoc,he, mul_div_cancel_right₀ _ hg.ne']
    simp only [hasNumerator,hc,Nat.floor_natCast]; exact ⟨hq,hp,he⟩

@[macro_inline] def computableLimit (e : K →+* ℝ) (recog : RecognizesRat K) (v : Fin n → Fin t → K)
    (g z : Fin t) (hg : 0 < v 0 g) (D : ℕ) : ℕ :=
  if h : rationalColumn recog v g z then Nat.find (show ∃ q, hasNumerator v g z q by
    obtain ⟨q,hq⟩ := (rationalColumn_spec e recog v g z hg).mp h
    exact ⟨q,(hasNumerator_spec e v g z hg q).mpr hq⟩)
  else D

theorem computableLimit_spec (e : K →+* ℝ) (recog : RecognizesRat K) (v : Fin n → Fin t → K)
    (g z : Fin t) (hg : 0 < v 0 g) (D : ℕ) :
    computableLimit e recog v g z hg D = stockLimit D (fun i z => e (v i z)) g z := by
  classical
  unfold computableLimit
  split
  · rename_i h
    have hc := (rationalColumn_spec e recog v g z hg).mp h
    rw [stockLimit,ite_eq_left hc,den,dite_eq_left hc]
    apply le_antisymm
    · exact Nat.find_min' _ ((hasNumerator_spec e v g z hg _).mpr (Nat.find_spec hc))
    · apply Nat.find_min' hc
      apply (hasNumerator_spec e v g z hg _).mp
      exact Nat.find_spec _
  · rename_i h; simp [stockLimit, mt (rationalColumn_spec e recog v g z hg).mpr h]

private def stockTest (w : Fin n → Fin t → K) (k : Fin t → ℕ) (x : BoundedAllocation (A := Fin n) k) : Prop :=
  Complete (boundedAllocation x) k ∧ ∀ a b z, 0 < (x b z).val →
    fieldUtil (w a) (boundedAllocation x b) - w a z ≤ fieldUtil (w a) (boundedAllocation x a)

private instance (w : Fin n → Fin t → K) (k : Fin t → ℕ) (x : BoundedAllocation (A := Fin n) k) :
    Decidable (stockTest w k x) := by unfold stockTest Complete; infer_instance

private theorem stockTest_spec (e : K →+* ℝ) (he : StrictMono e) (w : Fin n → Fin t → K) (k : Fin t → ℕ) :
    (∃ x, stockTest w k x) ↔ FeasibleEFX (fun i z => e (w i z)) k := by
  constructor
  · rintro ⟨x,hc,hh⟩
    refine ⟨boundedAllocation x,hc,?_⟩; intro a b z hz
    simpa only [map_sub,map_fieldUtil] using he.monotone (hh a b z hz)
  · rintro ⟨x,hc,hefx⟩
    let y (a : Fin n) (z : Fin t) : Fin (k z+1) := ⟨x a z,Nat.lt_succ_of_le
      ((Finset.single_le_sum (f := fun a => x a z) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans (hc z).le)⟩
    refine ⟨y,hc,?_⟩
    intro a b z hz
    apply he.le_iff_le.mp
    change e (fieldUtil (w a) (x b) - w a z) ≤ e (fieldUtil (w a) (x a))
    simpa only [map_sub,map_fieldUtil] using hefx a b z hz

def testIndex (v : Fin n → Fin t → K) (g : Fin t) (F : Fin t → ℕ) (r : Fin n) :=
  let w (i : Fin n) (z : Fin t) := (v i g)⁻¹ * v i z
  let W := Finset.univ.sup' Finset.univ_nonempty (fun i => fieldUtil (w i) F)
  UnitCoin.stock F g (n*(⌊W+1⌋₊+1)+r)

@[macro_inline] def testFamily (e : K →+* ℝ) (recog : RecognizesRat K) (v : Fin n → Fin t → K)
    (g : Fin t) (hg : 0 < v 0 g) (D : ℕ) : Bool :=
  let w (i : Fin n) (z : Fin t) := (v i g)⁻¹ * v i z
  decide (∀ y : (z : Fin t) → Fin (computableLimit e recog v g z hg D), ∀ r : Fin n,
    ∃ x, stockTest w (testIndex v g (fun z => y z) r) x)

private theorem map_floorNat (e : K →+* ℝ) (he : StrictMono e) (x : K) :
    ⌊e x⌋₊ = ⌊x⌋₊ := by
  simp only [← Int.floor_toNat]
  congr 1; apply Int.floor_eq_iff.mpr
  exact ⟨by simpa using he.monotone (Int.floor_le x),by simpa using he (Int.lt_floor_add_one x)⟩

theorem testFamily_spec (e : K →+* ℝ) (he : StrictMono e) (recog : RecognizesRat K)
    (v : Fin n → Fin t → K) (g : Fin t) (hg : 0 < v 0 g) (D : ℕ) :
    testFamily e recog v g hg D ↔ Pass (fun i z => e (v i z)) D g := by
  let w (i : Fin n) (z : Fin t) := (v i g)⁻¹ * v i z
  let w' := inUnits (fun i z => e (v i z)) g
  have heq (i z) : e (w i z) = w' i z := by simp [w,w',inUnits]
  have vmap : (fun i z => e (w i z)) = w' := funext fun i => funext fun z => heq i z
  have wm (F : Fin t → ℕ) : e (Finset.univ.sup' Finset.univ_nonempty (fun i => fieldUtil (w i) F)) = maxValue w' F := by
    rw [Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty e (fun a b => he.monotone.map_sup a b)]
    simp [Function.comp_def,maxValue,map_fieldUtil,heq]
  have htest (F : Fin t → ℕ) (r : Fin n) : testIndex v g F r =
      UnitCoin.stock F g (Fintype.card (Fin n) * (⌊maxValue w' F + 1⌋₊ + 1) + r) := by
    unfold testIndex; rw [← wm F,← map_one e,← map_add,map_floorNat e he,Fintype.card_fin]
  unfold testFamily; rw [decide_eq_true_eq]
  change (∀ y : (z : Fin t) → Fin (computableLimit e recog v g z hg D), ∀ r : Fin n,
    ∃ x, stockTest w (testIndex v g (fun j => y j) r) x) ↔ _
  constructor
  · intro h F hF r
    let Y (z : Fin t) : Fin (computableLimit e recog v g z hg D) := ⟨F z,by
      rw [computableLimit_spec]; exact hF z⟩
    let r' : Fin n := ⟨r.val,by simpa using r.isLt⟩
    have sol := (stockTest_spec e he w _).mp (h Y r')
    rw [vmap] at sol
    change FeasibleEFX w' (testIndex v g F r') at sol
    rwa [htest] at sol
  · intro h y r
    apply (stockTest_spec e he w _).mpr
    rw [vmap,htest]
    exact h _ (fun z => by rw [← computableLimit_spec e recog v g z hg D]; exact (y z).isLt)
      ⟨r.val,by simpa using r.isLt⟩

end FairInventories.Effective
