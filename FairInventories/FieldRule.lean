import FairInventories.EffectiveLocalization
import FairInventories.CoverCode

namespace FairInventories.Effective

open UnitTests
open IntegerLinear

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
variable {n t : ℕ} [NeZero n]

/-- Exact rational recognition for the chosen representation of the ordered field. -/
structure RecognizesRat (K : Type*) [DivisionRing K] where
  value : K → Option ℚ
  spec : ∀ x q, value x = some q ↔ (q : K) = x

private def price (r : RecognizesRat K) (v : Fin n → Fin t → K) (c z : Fin t) (a : Fin n) :=
  (r.value (v a z / v a c)).getD 0

private def denominator (r : RecognizesRat K) (v : Fin n → Fin t → K) (c : Fin t) :=
  ∏ i, ∏ z, (price r v c z i).den

private def weight (r : RecognizesRat K) (v : Fin n → Fin t → K) (c : Fin t) (i : Fin n) (z : Fin t) : ℤ :=
  let q := price r v c z i
  q.num * ((denominator r v c / q.den : ℕ) : ℤ)

private theorem denominator_pos (r : RecognizesRat K) (v : Fin n → Fin t → K) (c : Fin t) :
    0 < denominator r v c := Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Rat.den_pos _

private theorem cleared (r : RecognizesRat K) (v : Fin n → Fin t → K) (c z : Fin t) (i : Fin n)
    (hc : 0 < v i c) (h : (r.value (v i z / v i c)).isSome) :
    (denominator r v c : K) / v i c * v i z = weight r v c i z := by
  have hdiv₁ := Finset.dvd_prod_of_mem (fun z => (price r v c z i).den) (Finset.mem_univ z)
  have hdiv₂ := Finset.dvd_prod_of_mem (fun i => ∏ z, (price r v c z i).den) (Finset.mem_univ i)
  let q := price r v c z i
  let D := denominator r v c
  have hd : q.den ∣ D := hdiv₁.trans hdiv₂
  have hq : (q : K) = v i z / v i c := by
    apply (r.spec _ _).mp
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp h
    simpa [q,price,ha] using ha
  have h₁ : (q.den : K) * ((D/q.den : ℕ) : K) = D := by exact_mod_cast Nat.mul_div_cancel' hd
  have h₂ : (q.den : K) ≠ 0 := by exact_mod_cast Rat.den_nz q
  change (D : K) / v i c * v i z = _
  calc
    _ = D * (v i z / v i c) := by ring
    _ = (q.num : K) * ((D / q.den : ℕ) : K) := by
      rw [← hq,Rat.cast_def,← h₁]; field_simp
    _ = _ := by change _ = ((q.num * ((D / q.den : ℕ) : ℤ) : ℤ) : K); rw [Int.cast_mul,Int.cast_natCast]

private theorem not_comm_of_not_rat (e : K →+* ℝ) (v : Fin n → Fin t → K) (r : RecognizesRat K)
    (c z : Fin t) (i : Fin n) (hc : v i c ≠ 0) (h : ¬ (r.value (v i z / v i c)).isSome) :
    ¬ Commensurate (fun i z => e (v i z)) c z := by
  rintro ⟨q,hq,p,_,hm⟩
  have he : (q : K) * v i z = p * v i c := by apply e.injective; simpa using hm i
  have hq' : (q : K) ≠ 0 := by exact_mod_cast hq.ne'
  have hh : (((p : ℚ) / q : ℚ) : K) = v i z / v i c := by
    push_cast
    field_simp; linear_combination -he
  exact h (Option.isSome_iff_exists.mpr ⟨_,(r.spec _ _).mpr hh⟩)

private def Piece (P : (Fin t → ℕ) → Prop) (J : Finset (Fin t)) (F : Fin t → ℕ) :
    Sum (Formula t) ℕ → Prop
  | .inl f => ∀ k, f.eval k ↔ (∀ z ∉ J, k z = F z) ∧ P k
  | .inr M => ∀ k, (∀ z ∉ J, k z = F z) → (∀ z ∈ J, M ≤ k z) → P k

/-- A computable rule for each slice. Mixed columns use their constructive
budgets; incommensurable full-support slices search for robust allocations. -/
@[macro_inline] def fieldPiece (e : K →+* ℝ) (he : StrictMono e) (r : RecognizesRat K) (v : Fin n → Fin t → K)
    (hv : ∀ i z, 0 ≤ v i z) (live : ∀ z, ∃ i, 0 < v i z)
    (M : Fin t → ℕ) (hM : ∀ z, (∃ i, v i z = 0) → ∀ k, M z ≤ k z →
      FeasibleEFX (fun i z => e (v i z)) k) (J : Finset (Fin t)) (F : Fin t → ℕ) :
    {p : Sum (Formula t) ℕ // Piece (FeasibleEFX (fun i z => e (v i z))) J F p} := by
  if hj : J.Nonempty then
    let Z := J.filter (fun z => ∃ i, v i z = 0)
    if hZ : Z.Nonempty then
      let z := Z.min' hZ
      have hz : z ∈ Z := Z.min'_mem hZ
      obtain ⟨hzJ,h0⟩ := Finset.mem_filter.mp hz
      exact ⟨.inr (M z), fun k _ hk => hM z h0 k (hk z hzJ)⟩
    else
      have full (a : Fin n) (z : Fin t) (hz : z ∈ J) : 0 < v a z := by
        exact (hv a z).lt_of_ne fun h => hZ ⟨z,Finset.mem_filter.mpr ⟨hz,a,h.symm⟩⟩
      let c := J.min' hj
      have hc : c ∈ J := J.min'_mem hj
      if hrat : ∀ i z, z ∈ J → (r.value (v i z / v i c)).isSome then
        let scale (i : Fin n) : K := denominator r v c / v i c
        let v' (i : Fin n) (z : Fin t) := scale i * v i z
        refine ⟨.inl (SliceCode.slice v' J F (weight r v c)), ?_⟩
        intro k
        have h := SliceCode.slice_spec e he v' J F (weight r v c) (fun i z hz =>
          cleared r v c z i (full i c hc) (hrat i z hz)) k
        have hs (i) : 0 < e (scale i) := by
          rw [← map_zero e]; exact he (div_pos (by exact_mod_cast denominator_pos r v c) (full i c hc))
        simpa only [v',map_mul,feasibleEFX_rescale _ _ hs] using h
      else
        have ex : ∀ s, ∃ x, NatCertificate (fun i z => e (v i z)) J F s x := by
          classical
          push Not at hrat
          obtain ⟨i,z,hz,hh⟩ := hrat
          apply certificates_of_incommensurate _ (fun a z => by simpa using he.monotone (hv a z))
            (fun z => (live z).imp fun i h => by simpa using he h) _ (fun a z hz => by simpa using he (full a z hz))
            hc hz (not_comm_of_not_rat e v r c z i (full i c hc).ne' hh)
        exact ⟨.inr (certificateBound e he v J F ex),fun k ho hk => certificateBound_spec e he v J F ex k hk ho⟩
  else
    have hd : ∀ i z, z ∈ J → v i z = ((0 : Fin n → Fin t → ℤ) i z : K) :=
      fun _ z hz => (hj ⟨z,hz⟩).elim
    exact ⟨.inl (SliceCode.slice v J F 0), SliceCode.slice_spec e he v J F 0 hd⟩

@[macro_inline] def fieldDescription (e : K →+* ℝ) (he : StrictMono e) (r : RecognizesRat K) (v : Fin n → Fin t → K)
    (hv : ∀ i z, 0 ≤ v i z) (live : ∀ z, ∃ i, 0 < v i z)
    (M : Fin t → ℕ) (hM : ∀ z, (∃ i, v i z = 0) → ∀ k, M z ≤ k z →
      FeasibleEFX (fun i z => e (v i z)) k) : Formula t :=
  CoverCode.description (fun J F => (fieldPiece e he r v hv live M hM J F).val)

theorem fieldDescription_spec (e : K →+* ℝ) (he : StrictMono e) (r : RecognizesRat K)
    (v : Fin n → Fin t → K) (hv : ∀ i z, 0 ≤ v i z) (live : ∀ z, ∃ i, 0 < v i z)
    (M : Fin t → ℕ) (hM : ∀ z, (∃ i, v i z = 0) → ∀ k, M z ≤ k z →
      FeasibleEFX (fun i z => e (v i z)) k) (k : Fin t → ℕ) :
    (fieldDescription e he r v hv live M hM).eval k ↔ FeasibleEFX (fun i z => e (v i z)) k :=
  CoverCode.description_spec _ _ (fun J F => (fieldPiece e he r v hv live M hM J F).property) k

end FairInventories.Effective
