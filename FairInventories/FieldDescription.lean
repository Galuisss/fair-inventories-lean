import FairInventories.FieldRule
import FairInventories.EffectiveThreshold
import FairInventories.ZeroColumns

namespace FairInventories
open IntegerLinear

namespace IntegerLinear.Formula

/-- Set some free variables to zero, preserving bound variables under quantifiers. -/
def maskTerm {n} (h : Fin n → Bool) (t : Term n) : Term n :=
  ⟨t.constant,fun z => if h z then t.coef z else 0⟩

theorem maskTerm_val {n} (h : Fin n → Bool) (t : Term n) (k : Fin n → ℕ) :
    (maskTerm h t).val k = t.val (fun z => if h z then k z else 0) := by
  unfold Term.val maskTerm; congr 1; apply Finset.sum_congr rfl
  intro z _; cases he : h z <;> simp [he]

def maskVars {n} (h : Fin n → Bool) : Formula n → Formula n
  | .atom (.ge t) => .atom (.ge (maskTerm h t))
  | .atom (.dvd d t) => .atom (.dvd d (maskTerm h t))
  | .and p q => .and (p.maskVars h) (q.maskVars h)
  | .or p q => .or (p.maskVars h) (q.maskVars h)
  | .not p => .not (p.maskVars h)
  | .ex p => .ex (p.maskVars (Fin.cons true h))

theorem maskVars_spec {n} (p : Formula n) (h : Fin n → Bool) (k : Fin n → ℕ) :
    (p.maskVars h).eval k ↔ p.eval (fun z => if h z then k z else 0) := by
  induction p with
  | atom a => cases a <;> simp [maskVars,eval,Atom.Holds,maskTerm_val]
  | and _ _ hp hq => simp [maskVars,eval,hp,hq]
  | or _ _ hp hq => simp [maskVars,eval,hp,hq]
  | not _ hp => simp [maskVars,eval,hp]
  | ex p hp =>
    simp only [maskVars,eval]
    apply exists_congr; intro j; rw [hp]
    have he : (fun z => if Fin.cons (α := fun _ => Bool) true h z then Fin.cons (α := fun _ => ℕ) j k z else 0) =
        Fin.cons (α := fun _ => ℕ) j (fun z => if h z then k z else 0) := by
      funext z; cases z using Fin.cases <;> simp
    rw [he]

end IntegerLinear.Formula

theorem feasibleEFX_extend {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G] (v : A → G → ℝ)
    (H : Finset G) (k : H → ℕ) :
    FeasibleEFX v (extendStock H k) ↔ FeasibleEFX (fun a => restrictRow H (v a)) k := by
  classical
  constructor
  · rintro ⟨x,hc,he⟩
    let y (i : A) (z : H) := x i z
    have heq (a : A) : extendStock H (y a) = x a := by
      funext z
      by_cases hz : z ∈ H
      · simp [extendStock,y,hz]
      · have hi := (Finset.single_le_sum (f := fun i => x i z) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ a)).trans (hc z).le
        simp [extendStock,hz] at hi ⊢
        exact hi.symm
    refine ⟨y, ?_, ?_⟩
    · intro z; simpa [y,extendStock,z.property] using hc z.val
    · intro i j z hz
      simpa only [← util_extend, heq,restrictRow] using he i j z hz
  · rintro ⟨x,hc,he⟩
    refine ⟨fun i => extendStock H (x i), ?_, ?_⟩
    · intro z; by_cases hz : z ∈ H
      · simpa [extendStock,hz] using hc ⟨z,hz⟩
      · simp [extendStock,hz]
    · intro i j z hz
      by_cases h : z ∈ H
      · rw [util_extend,util_extend]; exact he i j ⟨z,h⟩ (by simpa [extendStock,h] using hz)
      · simp [extendStock,h] at hz

namespace Effective

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
variable {n t : ℕ} [NeZero n]

def liveType (v : Fin n → Fin t → K) (z : Fin t) : Bool := decide (∃ i, 0 < v i z)

def fillZero (v : Fin n → Fin t → K) (i : Fin n) (z : Fin t) : K :=
  if liveType v z then v i z else 1

theorem fill_live (v : Fin n → Fin t → K) (z : Fin t) : ∃ i, 0 < fillZero v i z := by
  by_cases h : ∃ i, 0 < v i z
  · simpa [fillZero,liveType,h] using h
  · simp [fillZero,liveType,h]

theorem fill_nonneg (v : Fin n → Fin t → K) (hv : ∀ i z, 0 ≤ v i z) (i z) :
    0 ≤ fillZero v i z := by unfold fillZero; split <;> simp [hv]

theorem fill_equiv (e : K →+* ℝ) (v : Fin n → Fin t → K) (hv : ∀ i z, 0 ≤ v i z) (k : Fin t → ℕ) :
    FeasibleEFX (fun i z => e (v i z)) k ↔
      FeasibleEFX (fun i z => e (fillZero v i z)) (fun z => if liveType v z then k z else 0) := by
  classical
  let H := Finset.univ.filter (fun z => liveType v z)
  have hm (z) : z ∈ H ↔ liveType v z := by simp [H]
  have ho (i z) (hz : z ∉ H) : e (v i z) = 0 := by
    have nh : ¬ ∃ a, 0 < v a z := by simpa [H,liveType] using hz
    rw [le_antisymm (not_lt.mp fun hh => nh ⟨i,hh⟩) (hv i z),map_zero]
  have hrow (i) : restrictRow H (fun z => e (fillZero v i z)) = restrictRow H (fun z => e (v i z)) := by
    funext z; simp [restrictRow,fillZero,(hm _).mp z.property]
  have heq : (fun z => if liveType v z then k z else 0) = extendStock H (fun z : H => k z) := by
    funext z; by_cases h : z ∈ H <;> simp_all [extendStock]
  rw [heq,feasibleEFX_extend]
  simp_rw [hrow]
  exact feasibleEFX_restrict_zero H _ _ ho

@[macro_inline] def description (e : K →+* ℝ) (he : StrictMono e) (r : RecognizesRat K)
    (v : Fin n → Fin t → K) (hv : ∀ i z, 0 ≤ v i z) (M : Fin t → ℕ)
    (hM : ∀ z, (∃ i, fillZero v i z = 0) → ∀ k, M z ≤ k z →
      FeasibleEFX (fun i z => e (fillZero v i z)) k) : Formula t :=
  (fieldDescription e he r (fillZero v) (fill_nonneg v hv) (fill_live v) M hM).maskVars (liveType v)

theorem description_spec (e : K →+* ℝ) (he : StrictMono e) (r : RecognizesRat K)
    (v : Fin n → Fin t → K) (hv : ∀ i z, 0 ≤ v i z) (M : Fin t → ℕ)
    (hM : ∀ z, (∃ i, fillZero v i z = 0) → ∀ k, M z ≤ k z →
      FeasibleEFX (fun i z => e (fillZero v i z)) k) (k : Fin t → ℕ) :
    (description e he r v hv M hM).eval k ↔ FeasibleEFX (fun i z => e (v i z)) k := by
  rw [description,Formula.maskVars_spec,fieldDescription_spec]
  exact (fill_equiv e v hv k).symm

end Effective
end FairInventories
