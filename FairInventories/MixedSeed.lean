import FairInventories.MixedNormalization

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G]

structure MixedSeed (v u : A → G → ℝ) (x : A → G → ℕ) (b : ℕ) : Prop where
  classEFX : MixedExchange.ClassEFX v u x
  classGap : ∀ a i, u a = u i → ∀ z, 0 < u a z →
    util (v a) (x i) - util (v a) (x a) ≤ v a z
  activeGap : ∀ a, u a ≠ 0 → ∀ i, util (v a) (x i) - util (v a) (x a) ≤ b
  zeroEF : ∀ a, u a = 0 → ∀ i, u i ≠ 0 → util (v a) (x i) ≤ util (v a) (x a)

theorem mixedSeed_of_exchange (v u : A → G → ℝ) (J : Set G) (k : G → ℕ)
    (x : A → G → ℕ) (b : ℕ)
    (hupos : ∀ a z, 0 ≤ u a z) (hout : ∀ a z, z ∉ J → u a z = 0)
    (hagree : ∀ a z, z ∈ J → v a z = u a z)
    (hx : MixedExchange.Admissible v u (fun a => cheapestPositive (u a)) J k b x) :
    MixedSeed v u x b := by
  classical
  have hnone (a : A) : cheapestPositive (u a) = none ↔ u a = 0 := by
    rw [cheapestPositive_none_iff]
    constructor
    · intro h
      ext z
      exact le_antisymm (h z) (hupos a z)
    · intro h z; simp [h]
  refine ⟨hx.2.2.1, ?_, ?_, ?_⟩
  · intro a i hai z huz
    have hne : cheapestPositive (u a) ≠ none := by
      intro hn
      rw [(hnone a).mp hn] at huz
      simp at huz
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hne
    have hic : cheapestPositive (u i) = some c := by rw [← hai]; exact hc
    have hs := hx.2.1 i
    change MixedExchange.PaymentShape J (cheapestPositive (u i)) b (x i) at hs
    rw [hic] at hs
    have hp := cheapestPositive_spec hc
    have hcJ : c ∈ J := by by_contra hn; rw [hout a c hn] at hp; simp at hp
    have hzJ : z ∈ J := by by_contra hn; rw [hout a z hn] at huz; linarith
    have hg := hx.2.2.1 a i hai c hs.1
    rw [hagree a c hcJ] at hg
    have hmin := hp.2 z huz
    rw [hagree a z hzJ]
    linarith
  · intro a ha i
    exact hx.2.2.2.1 a (by simpa [hnone] using ha) i
  · intro a ha i hi
    exact hx.2.2.2.2 a ((hnone a).mpr ha) i (by simpa [hnone] using hi)

theorem MixedSeed.add_common_positive {v u : A → G → ℝ} {x r : A → G → ℕ} {b : ℕ}
    (hx : MixedSeed v u x b) (hrEF : EF v r)
    (hrshare : ∀ a i, u a = u i → r a = r i)
    (hrpositive : ∀ a z, 0 < r a z → 0 < u a z) :
    MixedSeed v u (fun a => x a + r a) b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact MixedExchange.classEFX_add_of_new_prices hx.classEFX hrshare
      (fun a i hai z hz => hx.classGap a i hai z (hrpositive a z hz))
  · intro a i hai z hz
    have hg := hx.classGap a i hai z hz
    have hs : r i = r a := (hrshare a i hai).symm
    simpa only [util_add, hs, add_sub_add_right_eq_sub] using hg
  · intro a ha i
    have hg := hx.activeGap a ha i
    have he := hrEF a i
    simp only [util_add]
    linarith
  · intro a ha i hi
    have hg := hx.zeroEF a ha i hi
    simpa only [util_add] using add_le_add hg (hrEF a i)

theorem mixedSeed_of_ef {v u : A → G → ℝ} {x : A → G → ℕ} (b : ℕ)
    (hv : ∀ a z, 0 ≤ v a z) (he : EF v x) : MixedSeed v u x b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a i _ z _
    exact (sub_le_self _ (hv a z)).trans (he a i)
  · intro a i _ z _
    have h := he a i
    linarith [hv a z]
  · intro a _ i
    have h := he a i
    have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    linarith
  · intro a _ i _; exact he a i

end FairInventories
