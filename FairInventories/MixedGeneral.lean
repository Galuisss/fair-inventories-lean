import FairInventories.MixedZeroCompletion
import FairInventories.MixedPositivePreparation
import FairInventories.MixedAssembly
import FairInventories.MixedSingle
import FairInventories.ZeroColumns
import FairInventories.ProfileParameters
import FairInventories.Localization

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G]

set_option maxHeartbeats 2000000 in
theorem feasibleEFX_mixed_active (v : A → G → ℝ) (c : G) (η σ : ℝ)
    (hη : 0 < η) (hη1 : η ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hv : ∀ a z, 0 ≤ v a z) (hv1 : ∀ a z, v a z ≤ 1)
    (hvη : ∀ a z, 0 < v a z → η ≤ v a z)
    (hpos : ∃ a, 0 < v a c) (hzero : ∃ a, v a c = 0)
    (hsep : MixedSeparated v c σ) (ht : 2 ≤ Fintype.card G)
    (k : G → ℕ)
    (hactive : ∀ z, mixedA (Fintype.card A)
      (Fintype.card {a : A // ¬0 < v a c}) η σ ≤ k z → ∃ a, 0 < v a z)
    (hk : mixedM (Fintype.card A) (Fintype.card {a : A // 0 < v a c})
      (Fintype.card {a : A // ¬0 < v a c}) (Fintype.card G) η σ ≤ k c) :
    FeasibleEFX v k := by
  classical
  let P := {a : A // 0 < v a c}
  let Z := {a : A // ¬0 < v a c}
  let vP : P → G → ℝ := fun a => v a.val
  let vZ : Z → G → ℝ := fun a => v a.val
  obtain ⟨a₀, ha₀⟩ := hpos
  obtain ⟨z₀, hz₀⟩ := hzero
  letI : Nonempty P := ⟨⟨a₀, ha₀⟩⟩
  letI : Nonempty Z := ⟨⟨z₀, by simp [hz₀]⟩⟩
  let n := Fintype.card A
  let p := Fintype.card P
  let q := Fintype.card Z
  let t := Fintype.card G
  let b := mixedB η
  let H := mixedGeneralH b σ
  let A₀ := mixedA n q η σ
  let L := mixedL n q t η σ
  let D := mixedD n q t η σ
  let Q := mixedQ n q t η σ
  have hp : 1 ≤ p := Fintype.card_pos
  have hq : 1 ≤ q := Fintype.card_pos
  have hpn : p ≤ n := Fintype.card_subtype_le _
  have hn : p + q = n := by
    have hc := Fintype.card_subtype_compl (fun a : A => 0 < v a c)
    change q = n - p at hc
    omega
  have hb : 1 ≤ b := mixedB_one_le hη hη1
  have hAbounds := mixedA_bounds (n := n) hq hη hη1 hσ hσ1
  have hA : 1 ≤ A₀ := hq.trans hAbounds.2.1
  have hA2 : 2 ≤ A₀ := by dsimp [A₀]; have h := hAbounds.1; omega
  have hL : 1 ≤ L := by
    have ht' : 1 ≤ t - 1 := by omega
    have hA' : 1 ≤ A₀ - 1 := by omega
    have hU : 1 ≤ mixedU n q t η σ := by
      exact (Nat.mul_le_mul ht' hA').trans_eq (by simp [mixedU, A₀])
    have hLc : (mixedU n q t η σ : ℝ) / η ≤ L := Nat.le_ceil _
    have hUL : (mixedU n q t η σ : ℝ) ≤ (mixedU n q t η σ : ℝ) / η :=
      (le_div_iff₀ hη).mpr (mul_le_of_le_one_right (Nat.cast_nonneg _) hη1)
    have hU' : (1 : ℝ) ≤ mixedU n q t η σ := by exact_mod_cast hU
    exact_mod_cast hU'.trans (hUL.trans hLc)
  have hUL : (((t - 1) * (A₀ - 1) : ℕ) : ℝ) ≤ η * (L : ℝ) := by
    have hc : (mixedU n q t η σ : ℝ) / η ≤ L := Nat.le_ceil _
    have hh := (div_le_iff₀ hη).mp hc
    simpa [mixedU, A₀, mul_comm] using hh
  have hzc (a : Z) : vZ a c = 0 := le_antisymm (not_lt.mp a.property) (hv a.val c)
  obtain ⟨initial⟩ := exists_mixed_initial vZ c k A₀ L η hA hL hη hη1
    (fun a => hv a.val) (fun a => hv1 a.val) (fun a => hvη a.val) hzc hUL
  let J := initial.J
  let uP : P → G → ℝ := fun a => projectedUnit (vP a) J
  let uZ : Z → G → ℝ := fun a => projectedUnit (vZ a) J
  have hcJ : c ∈ J := initial.coin_mem
  have huneP (a : P) : uP a ≠ 0 := by
    intro hz
    have hprice : 0 < uP a c := by
      change 0 < projectedUnit (vP a) J c
      rw [projectedUnit_agree hcJ]
      exact mul_pos (projectionScale_pos _ _) a.property
    simp [hz] at hprice
  obtain ⟨winner, face, S, hface, hS, hSp, hPfair, hPcross, hPgap, hPcoin⟩ :=
    prepare_projected_positive_pool vP J c initial.F η σ H D hcJ hη hη1 hσ
      (fun a => hv a.val) (fun a => hv1 a.val) (fun a => hvη a.val)
      (fun a => a.property)
      (fun a i hai => hsep J hcJ a.val i.val (huneP a) (huneP i) hai)
      (mixedGeneralH_separates_base b σ hb hσ) initial.F_count
  let xp : P → G → ℕ := fun a => (if a = winner then initial.F else Pi.single c face) + S a
  have hSout (a : P) (z : G) (hz : z ∉ J) : S a z = 0 := by
    by_contra hn
    exact hz (hSp a z (Nat.pos_of_ne_zero hn)).1
  let d : G → ℕ := fun z => Fintype.card {a : A // 0 < v a z}
  have hd (z : G) (hz : z ∈ J) (hzc' : z ≠ c) : 0 < d z ∧ d z ≤ p + q := by
    obtain ⟨a, ha⟩ := hactive z (initial.large z hz hzc')
    refine ⟨Fintype.card_pos_iff.mpr ⟨⟨a, ha⟩⟩, ?_⟩
    simpa only [hn] using Fintype.card_subtype_le (fun a : A => 0 < v a z)
  have hcost : 2 * (p + q + q ^ 2) * H + (p + q) * b + 2 * q * b + q ^ 2 + p + q ≤ A₀ := by
    have h := mixed_general_cost_le_A (n := n) (H := H) hq hη hη1 hσ hσ1
      (mixedGeneralH_le b σ hb hσ hσ1)
    simpa only [A₀, ← hn, b, Nat.add_assoc] using h
  obtain ⟨completed⟩ := exists_mixed_zero_completion vZ c k A₀ L η initial S d H σ
    (fun a => hv a.val) (fun a => hv1 a.val) hη hη1
    (fun a => hvη a.val) hzc hσ
    (fun a i ha hi hai => hsep J hcJ a.val i.val ha hi hai)
    (mixedGeneralH_separates b σ) hS hSout hd hcost
  let R := positiveRounds v completed.rounds
  let RP : P → G → ℕ := fun a => R a.val
  let RZ : Z → G → ℕ := fun a => R a.val
  have hR : EF v R := positiveRounds_ef hv _
  have hRP : RP = positiveRounds vP completed.rounds := rfl
  have hRZ : RZ = positiveRounds vZ completed.rounds := rfl
  have hPfairR : EFX vP (fun a => xp a + RP a) := by
    apply efx_add_projected_rounds vP J xp completed.rounds (fun a => hv a.val)
    · exact (efx_row_scale_iff vP (fun a => projectionScale (vP a) J)
        (fun a => projectionScale_pos _ _) xp).mpr hPfair
    · intro a i hai
      have he := hPcross a i hai
      change util (fun z => projectionScale (vP a) J * vP a z) (xp i) ≤
        util (fun z => projectionScale (vP a) J * vP a z) (xp a)
      rw [util_row_scale, util_row_scale]
      exact mul_le_mul_of_nonneg_left he (projectionScale_pos (vP a) J).le
    · intro a i hai z hz
      have hzJ : z ∈ J := by
        by_contra hn
        simp [projectedUnit, hn] at hz
      have hpz : 0 < vP a z := by
        rw [projectedUnit_agree hzJ] at hz
        exact (mul_pos_iff_of_pos_left (projectionScale_pos _ _)).mp hz
      have he := hPgap a i hai z hzJ hpz
      change util (fun z => projectionScale (vP a) J * vP a z) (xp i) -
        util (fun z => projectionScale (vP a) J * vP a z) (xp a) ≤ projectionScale (vP a) J * vP a z
      rw [util_row_scale, util_row_scale]
      nlinarith [mul_nonneg (projectionScale_pos (vP a) J).le
        (sub_nonneg.mpr he)]
    · exact completed.rounds_out
  have hZfairR : EFX vZ (fun a => completed.x a + RZ a) :=
    efx_add_projected_rounds vZ J completed.x completed.rounds
      (fun a => hv a.val) completed.fair completed.cross completed.seed.classGap completed.rounds_out
  have hPcoinR (a i : P) :
      util (vP a) (xp i + RP i) - util (vP a) (xp a + RP a) ≤ vP a c := by
    have hg := hPcoin a i
    have hr := hR a.val i.val
    simp only [util_add]
    linarith
  have hZP (a : Z) (i : P) : util (vZ a) (xp i) ≤ util (vZ a) (completed.x a) := by
    let w := normalizedProjectionRows vZ J
    have hs : 0 < projectionScale (vZ a) J := projectionScale_pos _ _
    have hc : util (w a) (S i) ≤
        util (w a) (positiveRounds uZ (auxiliaryMaximum S) a) :=
      (cover_auxiliary_goods w uZ J S
        (fun a => projectedUnit_nonneg (hv a.val) J)
        (fun a z hz => (projectedUnit_agree hz).symm) hSout).2.2.2.1 a i
    have hf : util (w a) (if i = winner then initial.F else Pi.single c face) ≤
        util (w a) (initial.seed a) := by
      split_ifs
      · exact initial.pool a
      · have hzero : w a c = 0 := by simp [w, normalizedProjectionRows, hzc a]
        simp [util_single, hzero]
        exact Finset.sum_nonneg fun z _ =>
          mul_nonneg (mul_nonneg hs.le (hv a.val z)) (Nat.cast_nonneg _)
    have ht' := completed.better a
    have hh : util (w a) (xp i) ≤ util (w a) (completed.x a) := by
      dsimp [xp]
      simp only [util_add] at ht' ⊢
      exact (add_le_add hf hc).trans ht'
    change util (fun z => projectionScale (vZ a) J * vZ a z) (xp i) ≤
      util (fun z => projectionScale (vZ a) J * vZ a z) (completed.x a) at hh
    rw [util_row_scale, util_row_scale] at hh
    exact (mul_le_mul_iff_of_pos_left hs).mp hh
  have hbound (a : P) (i : Z) :
      util (v a.val) (completed.x i + completed.E) ≤ v a.val c * Q := by
    have hcount : (∑ z, (completed.x i z + completed.E z)) ≤ D :=
      count_single_with_ignored completed.x completed.E _ D completed.bound initial.envelope_count i
    have hval : util (v a.val) (completed.x i + completed.E) ≤ D :=
      (util_le_count (hv1 a.val)).trans (by exact_mod_cast hcount)
    have hQ : (D : ℝ) ≤ η * (Q : ℝ) := by
      simpa [Q, mixedQ, D, mul_comm] using
        (div_le_iff₀ hη).mp (Nat.le_ceil ((D : ℝ) / η))
    exact hval.trans (hQ.trans (mul_le_mul_of_nonneg_right
      (hvη a.val c a.property) (Nat.cast_nonneg Q)))
  have hSc : allocated S c ≤ A₀ := by
    have hs : allocated S c ≤ p * (2 * H + b) := by
      calc
        _ ≤ ∑ _a : P, (2 * H + b) := Finset.sum_le_sum fun a _ => hS a c
        _ = _ := by simp [p]
    have hc := hcost
    nlinarith
  have hfaceQ : face ≤ Q := hface
  have hcoinCost : allocated S c + (p - 1) * face + p * (Q + (p - 1)) ≤ k c := by
    have hpay := mixed_coin_payment_le p Q face hfaceQ
    have hsum : Q + p - 1 = Q + (p - 1) := by omega
    rw [hsum] at hpay
    have hk' : A₀ + (2 * p - 1) * Q + p * (p - 1) ≤ k c := hk
    omega
  let coins := k c - (allocated S c + (p - 1) * face + p * (Q + (p - 1)))
  let X := coins / p
  let tail := coins % p
  let xp' : P → G → ℕ := fun a => xp a + Pi.single c X
  have hgap' (a i : P) : util (vP a) (xp' i + RP i) -
      util (vP a) (xp' a + RP a) ≤ vP a c := by
    have he := hPcoinR a i
    simp only [xp', util_add] at he ⊢
    linarith
  have hfair' : EFX vP (fun a => xp' a + RP a) := by
    have he := efx_add_common_coin vP (fun a => xp a + RP a) c X hPfairR hPcoinR
    simpa [xp', add_assoc, add_comm, add_left_comm] using he
  apply mixed_population_assembly v c k xp' completed.x R completed.E Q tail
    hv ⟨a₀, ha₀⟩ ⟨z₀, hz₀⟩ hR hfair' hZfairR hgap'
  · intro a i
    have he := hZP a i
    simpa [xp', util_add, util_single, vZ, hzc a] using he
  · exact completed.ignored
  · exact hbound
  · exact Nat.mod_lt _ hp
  · intro z
    have hRstock : allocated R z = d z * completed.rounds z := positiveRounds_complete v _ z
    have hbase : allocated xp z = initial.F z + (if z = c then (p - 1) * face else 0) + allocated S z := by
      simp only [xp, allocated, Pi.add_apply, Finset.sum_add_distrib]
      have hsplit : (∑ a : P, (if a = winner then initial.F else Pi.single c face) z) =
          initial.F z + (p - 1) * (Pi.single c face : G → ℕ) z := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ winner)]
        simp only [ite_true]
        have hterms : ∀ a ∈ Finset.univ.erase winner,
            (if a = winner then initial.F else Pi.single c face) z = (Pi.single c face : G → ℕ) z := by
          intro a ha
          rw [ite_eq_right (Finset.ne_of_mem_erase ha)]
        rw [Finset.sum_congr rfl hterms]
        simp [p, add_comm]
      rw [hsplit]
      by_cases hz : z = c <;> simp [Pi.single_apply, hz]
    have hxp' : allocated xp' z = allocated xp z + if z = c then p * X else 0 := by
      simp [xp', allocated, Finset.sum_add_distrib, Pi.single_apply, p]
    rw [hxp', hbase, hRstock]
    by_cases hz : z = c
    · subst z
      simp only [ite_eq_left rfl, completed.coin.2.1, completed.coin.2.2, mul_zero, add_zero]
      have hx0 : allocated completed.x c = 0 := by simp [allocated, completed.coin.1]
      rw [hx0, initial.F_out c hcJ]
      have hdiv : p * X + tail = coins := by exact Nat.div_add_mod coins p
      dsimp [coins] at hdiv
      simp only [ite_true, zero_add, add_zero]
      change (p - 1) * face + allocated S c + p * X + (p * (Q + (p - 1)) + tail) = k c
      omega
    · simp only [ite_eq_right hz, add_zero, zero_add]
      have hs := completed.stock z hz
      omega

end FairInventories


namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G]

theorem feasibleEFX_mixed_coin (v : A → G → ℝ) (c : G) (η σ : ℝ)
    (hη : 0 < η) (hη1 : η ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hv : ∀ a z, 0 ≤ v a z) (hv1 : ∀ a z, v a z ≤ 1)
    (hvη : ∀ a z, 0 < v a z → η ≤ v a z)
    (hmixed : MixedColumn v c) (hsep : MixedSeparated v c σ) (k : G → ℕ)
    (hk : mixedM (Fintype.card A) (Fintype.card {a : A // 0 < v a c})
      (Fintype.card {a : A // ¬0 < v a c}) (Fintype.card G) η σ ≤ k c) :
    FeasibleEFX v k := by
  classical
  obtain ⟨a₀, ha₀⟩ := hmixed.1
  letI : Nonempty A := ⟨a₀⟩
  by_cases ht : 2 ≤ Fintype.card G
  · let H := Finset.univ.filter fun z => ∃ a, 0 < v a z
    let k' : G → ℕ := fun z => if z ∈ H then k z else 0
    have hcH : c ∈ H := by simp [H]; exact ⟨a₀, ha₀⟩
    have hzout (a : A) (z : G) (hz : z ∉ H) : v a z = 0 := by
      have hn : ¬∃ i, 0 < v i z := by simpa [H] using hz
      exact le_antisymm (not_lt.mp (fun hp => hn ⟨a, hp⟩)) (hv a z)
    have hq : 1 ≤ Fintype.card {a : A // ¬0 < v a c} := by
      obtain ⟨i, hi⟩ := hmixed.2
      exact Fintype.card_pos_iff.mpr ⟨⟨i, by simp [hi]⟩⟩
    have hA : 1 ≤ mixedA (Fintype.card A) (Fintype.card {a : A // ¬0 < v a c}) η σ :=
      hq.trans (mixedA_bounds (n := Fintype.card A) hq hη hη1 hσ hσ1).2.1
    have hactive (z : G) (hz : mixedA (Fintype.card A)
        (Fintype.card {a : A // ¬0 < v a c}) η σ ≤ k' z) : ∃ a, 0 < v a z := by
      by_cases hzH : z ∈ H
      · simpa [H] using hzH
      · simp only [k', ite_eq_right hzH] at hz
        omega
    have hfeas := feasibleEFX_mixed_active v c η σ hη hη1 hσ hσ1 hv hv1 hvη
      ⟨a₀, ha₀⟩ hmixed.2 hsep ht k' hactive (by simpa [k', hcH] using hk)
    apply (feasibleEFX_restrict_zero H v k hzout).mpr
    have heq : (fun z : H => k' z) = (fun z : H => k z) := by
      funext z
      simp [k', z.property]
    rw [← heq]
    exact (feasibleEFX_restrict_zero H v k' hzout).mp hfeas
  · letI : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨i, hi⟩ := hmixed.2
    apply feasibleEFX_of_zero_row v k i _ hv
    intro z
    simpa only [Subsingleton.elim z c] using hi

theorem feasibleEFX_mixed_coin_rat (v : A → G → ℝ) (c : G) (η σ : ℚ)
    (hη : 0 < η) (hη1 : η ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hv : ∀ a z, 0 ≤ v a z) (hv1 : ∀ a z, v a z ≤ 1)
    (hvη : ∀ a z, 0 < v a z → (η : ℝ) ≤ v a z)
    (hmixed : MixedColumn v c) (hsep : MixedSeparated v c (σ : ℝ)) (k : G → ℕ)
    (hk : rationalMixedM (Fintype.card A) (Fintype.card {a : A // 0 < v a c})
      (Fintype.card {a : A // ¬0 < v a c}) (Fintype.card G) η σ ≤ k c) :
    FeasibleEFX v k := by
  apply feasibleEFX_mixed_coin v c (η : ℝ) (σ : ℝ)
    (by exact_mod_cast hη) (by exact_mod_cast hη1)
    (by exact_mod_cast hσ) (by exact_mod_cast hσ1) hv hv1 hvη hmixed hsep k
  simpa only [mixedM_rat] using hk

end FairInventories

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G]

theorem mixed_coin_threshold (v : A → G → ℝ) (c : G) (η σ : ℝ)
    (hη : 0 < η) (hη1 : η ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hv : ∀ a z, 0 ≤ v a z) (hv1 : ∀ a z, v a z ≤ 1)
    (hvη : ∀ a z, 0 < v a z → η ≤ v a z)
    (hmixed : MixedColumn v c) (hsep : MixedSeparated v c σ) :
    ∃ M : ℕ,
      (M : ℝ) ≤ 588 * Fintype.card {a : A // 0 < v a c} *
        Fintype.card {a : A // ¬0 < v a c} * Fintype.card G *
        ((Fintype.card A : ℝ) + (Fintype.card {a : A // ¬0 < v a c} : ℝ) ^ 2) /
        (η ^ 3 * σ) ∧
      ∀ k, M ≤ k c → FeasibleEFX v k := by
  classical
  obtain ⟨a, ha⟩ := hmixed.1
  obtain ⟨i, hi⟩ := hmixed.2
  have hp : 1 ≤ Fintype.card {a : A // 0 < v a c} := Fintype.card_pos_iff.mpr ⟨⟨a, ha⟩⟩
  have hq : 1 ≤ Fintype.card {a : A // ¬0 < v a c} :=
    Fintype.card_pos_iff.mpr ⟨⟨i, by simp [hi]⟩⟩
  have ht : 1 ≤ Fintype.card G := Fintype.card_pos_iff.mpr ⟨c⟩
  refine ⟨_, mixedM_le_polynomial hp hq ht (Fintype.card_subtype_le _) hη hη1 hσ hσ1, ?_⟩
  exact feasibleEFX_mixed_coin v c η σ hη hη1 hσ hσ1 hv hv1 hvη hmixed hsep

theorem mixed_type_sufficient (v : A → G → ℝ) (hv : ∀ a z, 0 ≤ v a z)
    (c : G) (hmixed : MixedColumn v c) : Sufficient (FeasibleEFX v) {c} := by
  classical
  obtain ⟨a₀, ha₀⟩ := hmixed.1
  letI : Nonempty A := ⟨a₀⟩
  letI : Nonempty G := ⟨c⟩
  let w := rowNormalized v
  let η := eta w
  let σ := Real.sqrt (gamma w c)
  have hw (a : A) (z : G) : 0 ≤ w a z ∧ w a z ≤ 1 := rowNormalized_bounds v hv a z
  have hη : 0 < η ∧ η ≤ 1 := eta_bounds w
  have hσ : 0 < σ ∧ σ ≤ 1 :=
    ⟨Real.sqrt_pos.mpr (gamma_bounds w c).1, Real.sqrt_le_one.mpr (gamma_bounds w c).2⟩
  have hwmixed : MixedColumn w c := by
    refine ⟨⟨a₀, mul_pos (rowMultiplier_pos _) ha₀⟩, ?_⟩
    obtain ⟨i, hi⟩ := hmixed.2
    exact ⟨i, by simp [w, rowNormalized, hi]⟩
  refine ⟨mixedM (Fintype.card A) (Fintype.card {a : A // 0 < w a c})
    (Fintype.card {a : A // ¬0 < w a c}) (Fintype.card G) η σ, ?_⟩
  intro k hk
  apply (feasibleEFX_row_scale_iff v (fun a => rowMultiplier (v a)) (fun a => rowMultiplier_pos _) k).mp
  exact feasibleEFX_mixed_coin w c η σ hη.1 hη.2 hσ.1 hσ.2
    (fun a z => (hw a z).1) (fun a z => (hw a z).2)
    (fun a z hz => eta_le_entry w a z hz) hwmixed (gamma_separated w c) k
    (hk c (Set.mem_singleton c))

end FairInventories
