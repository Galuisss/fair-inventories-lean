import FairInventories.MixedSettlement
import FairInventories.Unenvied

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G]

noncomputable def mergeCoinPopulations (v : A → G → ℝ) (c : G)
    (xp : {a : A // 0 < v a c} → G → ℕ)
    (xz : {a : A // ¬0 < v a c} → G → ℕ) : A → G → ℕ := by
  classical
  exact fun a => if ha : 0 < v a c then xp ⟨a, ha⟩ else xz ⟨a, ha⟩

theorem mergeCoinPopulations_positive (v : A → G → ℝ) (c : G)
    (xp : {a : A // 0 < v a c} → G → ℕ)
    (xz : {a : A // ¬0 < v a c} → G → ℕ) (a : {a : A // 0 < v a c}) :
    mergeCoinPopulations v c xp xz a.val = xp a := by
  classical
  simp [mergeCoinPopulations, a.property]

theorem mergeCoinPopulations_zero (v : A → G → ℝ) (c : G)
    (xp : {a : A // 0 < v a c} → G → ℕ)
    (xz : {a : A // ¬0 < v a c} → G → ℕ) (a : {a : A // ¬0 < v a c}) :
    mergeCoinPopulations v c xp xz a.val = xz a := by
  classical
  simp [mergeCoinPopulations, a.property]

theorem allocated_mergeCoinPopulations (v : A → G → ℝ) (c : G)
    (xp : {a : A // 0 < v a c} → G → ℕ)
    (xz : {a : A // ¬0 < v a c} → G → ℕ) (z : G) :
    allocated (mergeCoinPopulations v c xp xz) z = allocated xp z + allocated xz z := by
  classical
  rw [allocated, ← Fintype.sum_subtype_add_sum_subtype (fun a => 0 < v a c)]
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    exact congrFun (mergeCoinPopulations_positive v c xp xz a) z
  · apply Finset.sum_congr rfl
    intro a _
    exact congrFun (mergeCoinPopulations_zero v c xp xz a) z

set_option maxHeartbeats 800000 in
/-- Assemble both populations after their bounded allocations and the full
rounds. The final unvalued remainder is put on an unenvied zero-coin bundle. -/
theorem mixed_population_assembly [DecidableEq A] [DecidableEq G]
    (v : A → G → ℝ) (c : G) (k : G → ℕ)
    (xp : {a : A // 0 < v a c} → G → ℕ)
    (xz : {a : A // ¬0 < v a c} → G → ℕ)
    (R : A → G → ℕ) (E : G → ℕ) (Q tail : ℕ)
    (hv : ∀ a z, 0 ≤ v a z) (hpos : ∃ a, 0 < v a c) (hzero : ∃ a, v a c = 0)
    (hR : EF v R)
    (hP : EFX (fun a : {a : A // 0 < v a c} => v a.val) (fun a => xp a + R a.val))
    (hZ : EFX (fun a : {a : A // ¬0 < v a c} => v a.val) (fun a => xz a + R a.val))
    (hPgap : ∀ a i : {a : A // 0 < v a c},
      util (v a.val) (xp i + R i.val) - util (v a.val) (xp a + R a.val) ≤ v a.val c)
    (hZP : ∀ a : {a : A // ¬0 < v a c}, ∀ i : {a : A // 0 < v a c},
      util (v a.val) (xp i) ≤ util (v a.val) (xz a))
    (hE : ∀ a : {a : A // ¬0 < v a c}, ∀ z, 0 < E z → v a.val z = 0)
    (hbound : ∀ a : {a : A // 0 < v a c}, ∀ i : {a : A // ¬0 < v a c},
      util (v a.val) (xz i + E) ≤ v a.val c * Q)
    (htail : tail < Fintype.card {a : A // 0 < v a c})
    (hstock : ∀ z, allocated xp z + allocated xz z + allocated R z + E z +
      (if z = c then Fintype.card {a : A // 0 < v a c} *
        (Q + (Fintype.card {a : A // 0 < v a c} - 1)) + tail else 0) = k z) :
    FeasibleEFX v k := by
  let P := {a : A // 0 < v a c}
  let Z := {a : A // ¬0 < v a c}
  obtain ⟨p₀, hp₀⟩ := hpos
  obtain ⟨z₀, hz₀⟩ := hzero
  letI : Nonempty P := ⟨⟨p₀, hp₀⟩⟩
  letI : Nonempty Z := ⟨⟨z₀, by simp [hz₀]⟩⟩
  let yp : P → G → ℕ := fun a => xp a + R a.val
  let yz : Z → G → ℕ := fun a => xz a + R a.val
  obtain ⟨π, hown, sink, hunenvied⟩ :=
    unenvied_permutation (fun a i : Z => util (v a.val) (yz i))
  let zfinal : Z → G → ℕ := fun a => if a = sink then yz (π a) + E else yz (π a)
  have hZperm : EFX (fun a : Z => v a.val) (fun a => yz (π a)) := by
    intro a i z hz
    exact (hZ a (π i) z hz).trans (hown a)
  have hZfinal : EFX (fun a : Z => v a.val) zfinal :=
    fun a i z hz => zero_goods_to_unenvied (C := Set.univ) (fun a _ i _ => hZperm a i)
      (fun a _ z hz => hE a z hz) (fun a _ => hunenvied a)
      a (Set.mem_univ _) i (Set.mem_univ _) z hz
  have hZutil (a i : Z) : util (v a.val) (zfinal i) = util (v a.val) (yz (π i)) := by
    dsimp [zfinal]
    split_ifs
    · rw [util_add, util_eq_of_zero_support (hE a), add_zero]
    · rfl
  have hsunk : v sink.val c = 0 := le_antisymm (not_lt.mp sink.property) (hv sink.val c)
  have hunenviedFinal (a : Z) : util (v a.val) (zfinal sink) ≤ util (v a.val) (zfinal a) := by
    rw [hZutil, hZutil]
    exact hunenvied a
  let X := mergeCoinPopulations v c yp zfinal
  have hXP (a : P) : X a.val = yp a := mergeCoinPopulations_positive v c yp zfinal a
  have hXZ (a : Z) : X a.val = zfinal a := mergeCoinPopulations_zero v c yp zfinal a
  have hPwithin : EFXWithin v X {a | 0 < v a c} := by
    intro a ha i hi z hz
    have hxa := hXP (⟨a, ha⟩ : P)
    have hxi := hXP (⟨i, hi⟩ : P)
    rw [hxi, hxa]
    exact hP ⟨a, ha⟩ ⟨i, hi⟩ z (by simpa only [hxi] using hz)
  have hZwithin : EFXWithin v X {a | v a c = 0} := by
    intro a ha i hi z hz
    change v a c = 0 at ha
    change v i c = 0 at hi
    have hna : ¬0 < v a c := by simp [ha]
    have hni : ¬0 < v i c := by simp [hi]
    have hxa := hXZ (⟨a, hna⟩ : Z)
    have hxi := hXZ (⟨i, hni⟩ : Z)
    rw [hxi, hxa]
    exact hZfinal ⟨a, hna⟩ ⟨i, hni⟩ z (by simpa only [hxi] using hz)
  have hgap : ∀ a, 0 < v a c → ∀ i, 0 < v i c →
      util (v a) (X i) - util (v a) (X a) ≤ v a c := by
    intro a ha i hi
    rw [hXP (⟨a, ha⟩ : P), hXP (⟨i, hi⟩ : P)]
    exact hPgap ⟨a, ha⟩ ⟨i, hi⟩
  have hcrossZP : ∀ a, v a c = 0 → ∀ i, 0 < v i c → util (v a) (X i) ≤ util (v a) (X a) := by
    intro a ha i hi
    let a' : Z := ⟨a, by simp [ha]⟩
    let i' : P := ⟨i, hi⟩
    rw [hXP i', hXZ a', hZutil a' a']
    have hb := hZP a' i'
    have hr := hR a i
    have ho := hown a'
    change util (v a) (xp i' + R i) ≤ util (v a) (xz (π a') + R (π a').val)
    have hstep : util (v a) (xp i' + R i) ≤ util (v a) (xz a' + R a) := by
      simpa only [util_add] using add_le_add hb hr
    exact hstep.trans ho
  have hcrossPZ : ∀ a, 0 < v a c → ∀ i, v i c = 0 →
      util (v a) (X i) - util (v a) (X a) ≤ v a c * Q := by
    intro a ha i hi
    let a' : P := ⟨a, ha⟩
    let i' : Z := ⟨i, by simp [hi]⟩
    rw [hXP a', hXZ i']
    have hb := hbound a' (π i')
    have hr := hR a (π i').val
    have hp0 : 0 ≤ util (v a) (xp a') :=
      Finset.sum_nonneg fun z _ => mul_nonneg (hv a z) (Nat.cast_nonneg _)
    have htarget : util (v a) (zfinal i') ≤
        util (v a) (xz (π i') + E) + util (v a) (R (π i').val) := by
      have he0 : 0 ≤ util (v a) E :=
        Finset.sum_nonneg fun z _ => mul_nonneg (hv a z) (Nat.cast_nonneg _)
      dsimp [zfinal, yz]
      split_ifs <;> simp only [util_add] at * <;> linarith
    change util (v a) (zfinal i') - util (v a) (xp a' + R a) ≤ _
    rw [util_add]
    linarith
  have hsinkunenvied : ∀ a, v a c = 0 → util (v a) (X sink.val) ≤ util (v a) (X a) := by
    intro a ha
    let a' : Z := ⟨a, by simp [ha]⟩
    rw [hXZ sink, hXZ a']
    exact hunenviedFinal a'
  have hzstock (z : G) : allocated zfinal z = allocated yz z + E z := by
    have hpoint (a : Z) : zfinal a z = yz (π a) z + if a = sink then E z else 0 := by
      by_cases ha : a = sink <;> simp [zfinal, ha]
    simp only [allocated, hpoint, Finset.sum_add_distrib]
    rw [Equiv.sum_comp π (fun a => yz a z)]
    rw [Fintype.sum_ite_eq' sink (fun _ => E z)]
  let kpre : G → ℕ := fun z => allocated xp z + allocated xz z + allocated R z + E z
  have hcomplete : Complete X kpre := by
    intro z
    rw [show (∑ a, X a z) = allocated X z from rfl,
      allocated_mergeCoinPopulations, hzstock]
    simp only [yp, yz, allocated, Pi.add_apply, Finset.sum_add_distrib]
    have hRsum : (∑ a : P, R a.val z) + (∑ a : Z, R a.val z) = ∑ a, R a z :=
      Fintype.sum_subtype_add_sum_subtype (fun a => 0 < v a c) (fun a => R a z)
    change (∑ a : P, xp a z) + (∑ a : P, R a.val z) +
      ((∑ a : Z, xz a z) + (∑ a : Z, R a.val z) + E z) = kpre z
    have hxp : (∑ a : P, xp a z) = allocated xp z := by
      apply Finset.sum_congr
      · ext a; simp
      · intro a _; rfl
    have hxz : (∑ a : Z, xz a z) = allocated xz z := by
      apply Finset.sum_congr
      · ext a; simp
      · intro a _; rfl
    change _ = allocated xp z + allocated xz z + allocated R z + E z
    calc
      _ = (∑ a : P, xp a z) + (∑ a : Z, xz a z) +
          ((∑ a : P, R a.val z) + (∑ a : Z, R a.val z)) + E z := by omega
      _ = _ := by rw [hxp, hxz, hRsum]; rfl
  have htail' : tail ≤ Fintype.card {a : A // 0 < v a c} - 1 := by omega
  have hresult := mixed_final_coin_settlement v X kpre c sink.val Q (Fintype.card {a : A // 0 < v a c} - 1) tail
    hv hsunk htail' hcomplete hPwithin hZwithin hgap hcrossZP hcrossPZ hsinkunenvied
  have hfinal : (fun z => kpre z + if z = c then Fintype.card {a : A // 0 < v a c} * (Q + (Fintype.card {a : A // 0 < v a c} - 1)) + tail else 0) = k := by
    funext z
    exact hstock z
  simpa only [hfinal] using hresult

end FairInventories
