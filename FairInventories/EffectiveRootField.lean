import FairInventories.EffectiveAlgebraicSign

namespace FairInventories
namespace EffectiveBasis
namespace AlgebraicInput

open scoped Polynomial

/-- Data of one common real algebraic field, with a certified isolating interval. -/
structure RootData where
  polynomial : ℚ[X]
  monic : polynomial.Monic
  irreducible : Irreducible polynomial
  lower : ℚ
  upper : ℚ
  existsRoot : ∃ θ : ℝ, RootCertificate polynomial lower upper θ

noncomputable def RootData.root (D : RootData) : ℝ := Classical.choose D.existsRoot

theorem RootData.certificate (D : RootData) : RootCertificate D.polynomial D.lower D.upper D.root :=
  Classical.choose_spec D.existsRoot

structure FieldRep (D : RootData) where
  num : ℚ[X]
  den : ℚ[X]
  den_ne : evalReal den D.root ≠ 0

noncomputable def repValue {D : RootData} (q : FieldRep D) : ℝ :=
  evalReal q.num D.root / evalReal q.den D.root

@[simp] theorem eval_polyMonomial (n : ℕ) (c : ℚ) (x : ℝ) :
    evalReal (polyMonomial n c) x = (c : ℝ) * x ^ n := by
  simp [polyMonomial_eq, evalReal]

@[simp] theorem eval_polyAdd (p q : ℚ[X]) (x : ℝ) :
    evalReal (polyAdd p q) x = evalReal p x + evalReal q x := by simp [polyAdd_eq, evalReal]

@[simp] theorem eval_polySub (p q : ℚ[X]) (x : ℝ) :
    evalReal (polySub p q) x = evalReal p x - evalReal q x := by simp [polySub_eq, evalReal]

@[simp] theorem eval_polyNeg (p : ℚ[X]) (x : ℝ) : evalReal (polyNeg p) x = -evalReal p x := by
  simp [polyNeg_eq, evalReal]

@[simp] theorem eval_polyMul (p q : ℚ[X]) (x : ℝ) :
    evalReal (polyMul p q) x = evalReal p x * evalReal q x := by simp [polyMul_eq, evalReal]

def repConst (D : RootData) (r : ℚ) : FieldRep D :=
  ⟨polyMonomial 0 r, polyMonomial 0 1, by simp⟩

@[simp] theorem repValue_const (D : RootData) (r : ℚ) : repValue (repConst D r) = r := by
  simp [repValue, repConst]

def repAdd {D : RootData} (q r : FieldRep D) : FieldRep D :=
  ⟨polyAdd (polyMul q.num r.den) (polyMul r.num q.den), polyMul q.den r.den,
    by simpa using mul_ne_zero q.den_ne r.den_ne⟩

def repMul {D : RootData} (q r : FieldRep D) : FieldRep D :=
  ⟨polyMul q.num r.num, polyMul q.den r.den, by simpa using mul_ne_zero q.den_ne r.den_ne⟩

def repNeg {D : RootData} (q : FieldRep D) : FieldRep D := ⟨polyNeg q.num, q.den, q.den_ne⟩

theorem repValue_add {D : RootData} (q r : FieldRep D) : repValue (repAdd q r) = repValue q + repValue r := by
  simp only [repValue, repAdd, eval_polyAdd, eval_polyMul]
  field_simp [q.den_ne, r.den_ne]

theorem repValue_mul {D : RootData} (q r : FieldRep D) : repValue (repMul q r) = repValue q * repValue r := by
  simp only [repValue, repMul, eval_polyMul]
  ring

theorem repValue_neg {D : RootData} (q : FieldRep D) : repValue (repNeg q) = -repValue q := by
  simp only [repValue, repNeg, eval_polyNeg]
  ring

def repInv {D : RootData} (q : FieldRep D) : FieldRep D :=
  if hz : polyIsZero (rationalRemainder q.num D.polynomial D.monic) then repConst D 0
  else ⟨q.den, q.num, by
    intro hnum
    apply hz
    apply (polyIsZero_iff _).mpr
    rw [rationalRemainder_eq]
    exact (eval_zero_iff_remainder D.polynomial D.monic D.irreducible D.root D.certificate.root q.num).mp hnum⟩

theorem repValue_inv {D : RootData} (q : FieldRep D) : repValue (repInv q) = (repValue q)⁻¹ := by
  unfold repInv
  split_ifs with hz
  · have hnum : evalReal q.num D.root = 0 :=
      (eval_zero_iff_remainder D.polynomial D.monic D.irreducible D.root D.certificate.root q.num).mpr
        (by rw [← rationalRemainder_eq q.num D.polynomial D.monic]; exact (polyIsZero_iff _).mp hz)
    rw [repValue_const]
    simp [repValue, hnum]
  · simp [repValue]

def repSetoid (D : RootData) : Setoid (FieldRep D) :=
  ⟨fun q r => repValue q = repValue r, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩

abbrev RootField (D : RootData) := Quotient (repSetoid D)

noncomputable def embedFun (D : RootData) : RootField D → ℝ := Quotient.lift repValue (fun _ _ h => h)

theorem embedFun_injective (D : RootData) : Function.Injective (embedFun D) := by
  intro x y
  induction x using Quotient.inductionOn with
  | h q =>
    induction y using Quotient.inductionOn with
    | h r =>
      change repValue q = repValue r → _
      exact fun h => Quotient.sound h

instance rootZero (D : RootData) : Zero (RootField D) := ⟨Quotient.mk _ (repConst D 0)⟩
instance rootOne (D : RootData) : One (RootField D) := ⟨Quotient.mk _ (repConst D 1)⟩

instance rootAdd (D : RootData) : Add (RootField D) := ⟨Quotient.map₂ repAdd (by
  intro q₁ q₂ hq r₁ r₂ hr
  change repValue (repAdd q₁ r₁) = repValue (repAdd q₂ r₂)
  simp only [repValue_add]
  exact congrArg₂ (· + ·) hq hr)⟩

instance rootMul (D : RootData) : Mul (RootField D) := ⟨Quotient.map₂ repMul (by
  intro q₁ q₂ hq r₁ r₂ hr
  change repValue (repMul q₁ r₁) = repValue (repMul q₂ r₂)
  simp only [repValue_mul]
  exact congrArg₂ (· * ·) hq hr)⟩

instance rootNeg (D : RootData) : Neg (RootField D) := ⟨Quotient.map repNeg (by
  intro q r h
  change repValue (repNeg q) = repValue (repNeg r)
  simp only [repValue_neg]
  exact congrArg Neg.neg h)⟩

instance rootInv (D : RootData) : Inv (RootField D) := ⟨Quotient.map repInv (by
  intro q r h
  change repValue (repInv q) = repValue (repInv r)
  simp only [repValue_inv]
  exact congrArg Inv.inv h)⟩

@[simp] theorem embed_zero (D : RootData) : embedFun D 0 = 0 := by
  change repValue (repConst D 0) = 0
  simp
@[simp] theorem embed_one (D : RootData) : embedFun D 1 = 1 := by
  change repValue (repConst D 1) = 1
  simp
@[simp] theorem embed_add (D : RootData) (x y : RootField D) : embedFun D (x + y) = embedFun D x + embedFun D y := by
  induction x using Quotient.inductionOn with | h q =>
    induction y using Quotient.inductionOn with | h r => exact repValue_add q r
@[simp] theorem embed_mul (D : RootData) (x y : RootField D) : embedFun D (x * y) = embedFun D x * embedFun D y := by
  induction x using Quotient.inductionOn with | h q =>
    induction y using Quotient.inductionOn with | h r => exact repValue_mul q r
@[simp] theorem embed_neg (D : RootData) (x : RootField D) : embedFun D (-x) = -embedFun D x := by
  induction x using Quotient.inductionOn with | h q => exact repValue_neg q
@[simp] theorem embed_inv (D : RootData) (x : RootField D) : embedFun D x⁻¹ = (embedFun D x)⁻¹ := by
  induction x using Quotient.inductionOn with | h q => exact repValue_inv q

instance rootField (D : RootData) : Field (RootField D) :=
  Field.ofMinimalAxioms _
    (fun a b c => embedFun_injective D (by simp [add_assoc]))
    (fun a => embedFun_injective D (by simp))
    (fun a => embedFun_injective D (by simp))
    (fun a b c => embedFun_injective D (by simp [mul_assoc]))
    (fun a b => embedFun_injective D (by simp [mul_comm]))
    (fun a => embedFun_injective D (by simp))
    (fun a ha => embedFun_injective D (by
      have hne : embedFun D a ≠ 0 := by intro h; apply ha; apply embedFun_injective D; simpa using h
      simp [hne]))
    (embedFun_injective D (by simp))
    (fun a b c => embedFun_injective D (by simp [mul_add]))
    ⟨0, 1, fun h => by have hh := congrArg (embedFun D) h; simpa using hh⟩

/-- The real embedding of the computational field. -/
noncomputable def embed (D : RootData) : RootField D →+* ℝ where
  toFun := embedFun D
  map_zero' := embed_zero D
  map_one' := embed_one D
  map_add' := embed_add D
  map_mul' := embed_mul D

end AlgebraicInput
end EffectiveBasis
end FairInventories
