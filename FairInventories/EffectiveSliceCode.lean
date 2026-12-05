import FairInventories.SliceCode

namespace FairInventories.SliceCode
open IntegerLinear EffectiveBasis

variable {n t : ℕ}

/-- Computable enumeration of a finite encoded type. -/
def elements (X : Type*) [Fintype X] [Encodable X] : List X :=
  let r (a b : X) := Encodable.encode a ≤ Encodable.encode b
  letI : DecidableRel r := fun _ _ => inferInstanceAs (Decidable (_ ≤ _))
  letI : IsTrans X r := ⟨fun _ _ _ => le_trans⟩
  letI : Std.Total r := ⟨fun _ _ => le_total _ _⟩
  letI : Std.Antisymm r := ⟨fun _ _ ha hb => Encodable.encode_injective (le_antisymm ha hb)⟩
  Finset.univ.sort r

@[simp] theorem mem_elements {X : Type*} [Fintype X] [Encodable X] (a : X) :
    a ∈ elements X := by simp [elements]

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

def offvalue (v : Fin n → Fin t → K) (J : Finset (Fin t)) (f : Fin n → Fin t → ℕ)
    (i a : Fin n) : K := ∑ z, if z ∈ J then 0 else v i z * f a z

def cutoff (v : Fin n → Fin t → K) (J : Finset (Fin t)) (f : Fin n → Fin t → ℕ)
    (i a : Fin n) (z : Fin t) :=
  ⌊v i z + offvalue v J f i i - offvalue v J f i a⌋

def weights (d : Fin n → Fin t → ℤ) (J : Finset (Fin t)) (i : Fin n) (z : Fin t) :=
  if z ∈ J then d i z else 0

def slice (v : Fin n → Fin t → K) (J : Finset (Fin t)) (F : Fin t → ℕ) (d : Fin n → Fin t → ℤ) :
    Formula t :=
  Formula.and (Formula.all (List.ofFn fun z => if z ∈ J then Formula.yes else
      Formula.eqT (.var z) (.const (F z))))
    (Formula.any ((elements (BoundedAllocation (A := Fin n) F)).map fun f =>
      Formula.existsBlock (n*t) (allocation J (boundedAllocation f) (weights d J) (cutoff v J (boundedAllocation f)))))

theorem slice_spec (e : K →+* ℝ) (he : StrictMono e) (v : Fin n → Fin t → K)
    (J : Finset (Fin t)) (F : Fin t → ℕ) (d : Fin n → Fin t → ℤ)
    (hd : ∀ i z, z ∈ J → v i z = (d i z : K)) (k : Fin t → ℕ) :
    (slice v J F d).eval k ↔ (∀ z ∉ J, k z = F z) ∧ FeasibleEFX (fun i z => e (v i z)) k := by
  have outsideTest :
      (Formula.all (List.ofFn fun z => if z ∈ J then Formula.yes else
        Formula.eqT (.var z) (.const (F z)))).eval k ↔ ∀ z ∉ J, k z = F z := by
    rw [Formula.eval_all]; simp only [List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff]
    constructor
    · intro h z hz; simpa [hz] using h z
    · intro h z; by_cases hz : z ∈ J <;> simp [hz,h]
  change (_ ∧ _) ↔ _
  rw [outsideTest,Formula.eval_any]
  apply and_congr_right
  intro hK
  have check (f x : Fin n → Fin t → ℕ) (hfix : ∀ a z, z ∉ J → x a z = f a z) :
      (∀ i a z, 0 < x a z → (∑ j, weights d J i j * (x a j : ℤ)) -
        (∑ j, weights d J i j * (x i j : ℤ)) ≤ cutoff v J f i a z) ↔
      EFX (fun i z => e (v i z)) x := by
    have hval (i a) : fieldUtil (v i) (x a) =
        ((∑ z, weights d J i z * (x a z : ℤ) : ℤ) : K) + offvalue v J f i a := by
      simp only [fieldUtil,offvalue,Int.cast_sum,Int.cast_mul,Int.cast_natCast,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro z _
      by_cases hz : z ∈ J
      · simp [weights,hz,hd i z hz]
      · simp [weights,hz,hfix a z hz]
    have comp (i a z) :
        ((∑ j, weights d J i j * (x a j : ℤ)) - (∑ j, weights d J i j * (x i j : ℤ))
          ≤ cutoff v J f i a z) ↔
          util (fun z => e (v i z)) (x a) - e (v i z) ≤ util (fun z => e (v i z)) (x i) := by
      rw [cutoff,Int.le_floor,Int.cast_sub,← map_fieldUtil e (v i) (x a),
        ← map_fieldUtil e (v i) (x i),← map_sub,he.le_iff_le,hval,hval]
      constructor <;> intro h <;> linarith
    exact ⟨fun h i a z hz => (comp i a z).mp (h i a z hz),fun h i a z hz => (comp i a z).mpr (h i a z hz)⟩
  constructor
  · rintro ⟨q,hq,ht⟩
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hq
    obtain ⟨x,hc,hfix,hcut⟩ := (exists_allocation_spec ..).mp ht
    exact ⟨x,hc,(check _ _ hfix).mp hcut⟩
  · rintro ⟨x,hc,hefx⟩
    let f (a : Fin n) (z : Fin t) : Fin (F z + 1) :=
      if hz : z ∈ J then 0 else ⟨x a z,Nat.lt_succ_of_le (by
        rw [← hK z hz,← hc z]; exact Finset.single_le_sum (f := fun i => x i z)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))⟩
    have hfix (a z) (hz : z ∉ J) : x a z = boundedAllocation f a z := by simp [boundedAllocation,f,hz]
    refine ⟨_,List.mem_map.mpr ⟨f,mem_elements _,rfl⟩,(exists_allocation_spec ..).mpr
      ⟨x,hc,hfix,(check _ _ hfix).mpr hefx⟩⟩

end FairInventories.SliceCode
