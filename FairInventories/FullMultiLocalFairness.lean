import FairInventories.FullMultiStages
import FairInventories.FullBaseGuarantees
import FairInventories.FullLocalFairness
import FairInventories.FullCrossLedger

namespace FairInventories.FullSupport

open StableEF
variable {A G : Type*} [Fintype A] [Nonempty A] [Fintype G] [DecidableEq A] [DecidableEq G]

set_option maxHeartbeats 2000000 in
theorem multi_local_efx (a : A → G → ℝ) (c : G) {t : ℕ} {m P : ℝ}
    (B : BankProfile a t m P) (k : G → ℕ) (p : G → ℝ) (U : MultiSetup a c B k p)
    (R : MultiRelease a c B k p U)
    (F : MultiCash a c B k p U R.income R.release.face R.shift)
    (S : MultiStages R F) (ht : 1 ≤ t) (hm : 0 < m)
    (hc : ∀ i, a i c = 1) (ha : ∀ i z, 0 ≤ a i z) :
    ∀ i j, multiClassOf a c B k i = multiClassOf a c B k j → ∀ z,
      0 < multiSettledBundle R F S j z →
      intUtil (a i) (multiSettledBundle R F S j) - a i z ≤
        intUtil (a i) (multiSettledBundle R F S i) := by
  classical
  intro i j hij z hz
  let C := multiClassOf a c B k i
  let I := ClassMember a c B k C
  let i' : I := ⟨i, rfl⟩
  let j' : I := ⟨j, hij.symm⟩
  let active := activeSet a c B.R k
  let base := inventoryBase a c B.R k active t m B.θ B.u
  let M := base i
  let av : I → G → ℝ := fun l => a l.val
  let h : I → ℝ := fun l => U.price l.val
  let batch : I → G → ℕ := fun l => U.awards.batch.bundle l.val
  let common : I → G → ℕ := fun l => U.awards.common.bundle l.val
  let purchases : I → G → ℕ := fun l => R.release.purchases l.val
  let level : I → ℤ := fun l => F.accounts.level l.val
  let face : I → ℤ := fun l => U.awards.face l.val + R.release.face l.val
  let q : I → ℤ := fun l => S.q l.val
  let trade : I → G → ℤ := fun l => S.trade l.val
  let α : I → ℝ := fun l => R.income l.val
  let ℓ : I → ℝ := fun l => S.optionPrice l.val
  let d : I → G → ℝ := fun l => R.corrections.globalMatrix l.val
  have classEq (l r : I) : multiClassOf a c B k l.val = multiClassOf a c B k r.val :=
    l.property.trans r.property.symm
  have baseEq (l : I) : base l.val = M :=
    inventoryBase_same_class a c B.R k active B.θ B.u ht hm hc ha (classEq l i')
  have minWinner (l : A) (hl : multiClassOf a c B k l = multiClassOf a c B k U.winner) :
      U.price U.winner ≤ U.price l := U.winner_min l (hl.trans U.winner_class)
  have bprice (l : I) : av l (U.pay C) = h l := by
    change a l.val (U.pay C) = U.price l.val
    rw [U.price_eq, l.property]
  have small_price (l : I) (g : G) (hg : g ∈ insert c active) (hp : 0 < av l g) :
      h l * (1 - deviation d l) ≤ av l g := by
    rcases Finset.mem_insert.mp hg with he | hgS
    · rw [he]
      change U.price l.val * (1 - deviation R.corrections.globalMatrix l.val) ≤ a l.val c
      rw [hc]
      nlinarith [deviation_nonneg R.corrections.globalMatrix l.val,
        hm.trans_le (U.price_bounds l.val).1, (U.price_bounds l.val).2]
    · exact R.corrections.global_minimum_price l.val g hgS hp
  have effect (l r : I) :
      (∑ g, (av l g / h l - 1) * ((trade r g : ℝ) - (trade l g : ℝ))) =
        ∑ g, d l g * ((trade r g : ℝ) - (trade l g : ℝ)) := by
    apply Finset.sum_congr rfl
    intro g _
    by_cases hg : g ∈ R.corrections.types C
    · have hf := R.corrections.global_formula l.val g (by simpa [l.property] using hg)
      rw [show d l g = av l g / h l - 1 from hf]
    · have hl := S.trade_off l.val g (by simpa [l.property] using hg)
      have hr := S.trade_off r.val g (by simpa [r.property] using hg)
      simp [trade, hl, hr]
  have option (l r : I) :
      (level r : ℝ) / h l - ℓ r ≤ (level l : ℝ) / h l - ℓ l := by
    have he := S.option_preference l.val r.val (classEq l r)
    have hlevel (r : I) : (level r : ℝ) / h l =
        if F.accounts.isUpper r.val then 1 / h l else 0 := by
      by_cases hr : r.val ∈ F.accounts.upperSet <;>
        simp [level, F.accounts.level_eq, CashAccounts.isUpper, hr]
    rw [hlevel, hlevel]
    exact he
  have support (l : I) (g : G) (hg : trade l g ≠ 0) : 0 < M g := by
    have hgT : g ∈ R.corrections.types C := by
      by_contra hn
      exact hg (S.trade_off l.val g (by simpa [l.property] using hn))
    have hgS : g ∈ active := R.corrections.subset C hgT
    have hpos : 0 < a i g := R.corrections.positive C i' g hgT
    have hres := inventoryBase_reserve a c B.R k active t m B.θ B.u i hgS
      ((activeSet_spec a c B.R k g).mp hgS).1 hpos
    change reserve t m + 10 ≤ M g at hres
    omega
  have basePrice (l : I) (g : G) (hg : 0 < M g) :
      h l * (1 - deviation d l) ≤ av l g := by
    rcases inventoryBase_class_held_source a c B k ha l.val i (classEq l i') g hg with hgc | ⟨hgS, hp⟩ | hhigh
    · apply small_price l g (by simp [hgc])
      simp [av, hgc, hc]
    · exact small_price l g (Finset.mem_insert_of_mem hgS) hp
    · have hmin := hhigh l.val
      change U.price l.val * (1 - deviation R.corrections.globalMatrix l.val) ≤ a l.val g
      nlinarith [deviation_nonneg R.corrections.globalMatrix l.val,
        hm.trans_le (U.price_bounds l.val).1, (U.price_bounds l.val).2]
  have commonProtected (l r : I) (g : G) (hg : 0 < common r g) :
      ((q r : ℝ) + α r + ℓ r) - ((q l : ℝ) + α l + ℓ l) +
        (∑ g, d l g * ((trade r g : ℝ) - (trade l g : ℝ))) ≤ 0 := by
    have hrw : r.val = U.winner := by
      by_contra hn
      have he := U.awards.common.bundle_eq
      have hz : U.awards.common.bundle r.val g = 0 := by rw [he]; simp [commonBundle, hn]
      change 0 < U.awards.common.bundle r.val g at hg
      omega
    have hlC : multiClassOf a c B k l.val = U.protectedClass :=
      (classEq l r).trans (hrw ▸ U.winner_class)
    have hh := S.protected_comparison l.val hlC
    simpa only [q, α, ℓ, d, trade, hrw] using hh
  have fair := settledBundle_efx_sources av h M batch common purchases c (U.pay C)
    F.accounts.X (F.charge C) (reserve t m) (R.shift C) level face q trade α ℓ d
    (fun l => ⟨hm.trans_le (U.price_bounds l.val).1, (U.price_bounds l.val).2⟩)
    (fun l => hc l.val) bprice (fun l => ha l.val)
    (fun l r => combined_class_preferences U.awards R.release minWinner l.val r.val (classEq l r))
    option effect (fun l r => S.comparison l.val r.val (classEq l r)) support basePrice
    (fun l r g hg => combined_batch_deletion U.awards R.release minWinner l.val r.val (classEq l r) g hg)
    commonProtected (fun l r g hg => by
      have hrC : multiClassOf a c B k r.val = U.receiver := by
        by_contra hn
        have hzero := (R.release.off_class r.val hn).1
        change 0 < R.release.purchases r.val g at hg
        rw [hzero] at hg
        simp at hg
      have hlC : multiClassOf a c B k l.val = U.receiver := (classEq l r).trans hrC
      have hp := R.release.purchase_positive l.val r.val hlC g hg
      exact small_price l g hp.1 hp.2)
  let Y := globalSettledBundle base (fun l => U.awards.bundle l + R.release.purchases l) c
    (fun l => U.pay (multiClassOf a c B k l)) F.accounts.X
    (fun l => F.charge (multiClassOf a c B k l)) (reserve t m)
    (fun l => R.shift (multiClassOf a c B k l)) F.accounts.level
    (fun l => U.awards.face l + R.release.face l) S.q S.trade
  have localEq (l : I) : Y l.val =
      settledBundle M (fun l => batch l + common l + purchases l) 0 c (U.pay C)
        F.accounts.X (F.charge C) (reserve t m) (R.shift C) level face q trade l := by
    unfold Y globalSettledBundle
    rw [baseEq l]
    dsimp only
    rw [l.property]
    rfl
  have hz' : 0 < settledBundle M (fun l => batch l + common l + purchases l) 0 c (U.pay C)
      F.accounts.X (F.charge C) (reserve t m) (R.shift C) level face q trade j' z := by
    rw [← localEq]
    exact hz
  have he := fair i' j' z hz'
  rw [← localEq j', ← localEq i'] at he
  exact he

end FairInventories.FullSupport
