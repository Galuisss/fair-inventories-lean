import FairInventories.MixedNormalization

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G]

theorem efx_add_classwise_positive_rounds (v u : A → G → ℝ) (J : Set G)
    (scale : A → ℝ) (x r : A → G → ℕ)
    (hv : ∀ a z, 0 ≤ v a z) (hs : ∀ a, 0 < scale a)
    (hagree : ∀ a z, z ∈ J → u a z = scale a * v a z)
    (hout : ∀ a z, z ∉ J → u a z = 0)
    (he : EFX v x)
    (hcross : ∀ a i, u a ≠ u i → util (v a) (x i) ≤ util (v a) (x a))
    (hcontains : ∀ a c, cheapestPositive (u a) = some c → 0 < x a c)
    (hrEF : EF v r)
    (hrsupport : ∀ a z, 0 < r a z → z ∈ J ∧ 0 < v a z)
    (hrshare : ∀ a i, u a = u i → r a = r i) :
    EFX v (fun a => x a + r a) := by
  classical
  have hclass : MixedExchange.ClassEFX v u (fun a => x a + r a) := by
    apply MixedExchange.classEFX_add_of_new_prices (fun a i _ => he a i) hrshare
    intro a i hai z hz
    have hzdata := hrsupport a z hz
    have huz : 0 < u a z := by rw [hagree a z hzdata.1]; exact mul_pos (hs a) hzdata.2
    have hne : cheapestPositive (u a) ≠ none := by
      intro hn
      have hbad := (cheapestPositive_none_iff _).mp hn z
      linarith
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hne
    have hci : cheapestPositive (u i) = some c := by rw [← hai]; exact hc
    have hgap := he a i c (hcontains i c hci)
    have hp := cheapestPositive_spec hc
    have hcJ : c ∈ J := by
      by_contra hn
      rw [hout a c hn] at hp
      simp at hp
    have hmin := hp.2 z huz
    rw [hagree a c hcJ, hagree a z hzdata.1] at hmin
    have hprice := (mul_le_mul_iff_of_pos_left (hs a)).mp hmin
    linarith
  intro a i z hz
  by_cases hai : u a = u i
  · exact hclass a i hai z hz
  · have hc := hcross a i hai
    have hr := hrEF a i
    simp only [util_add]
    linarith [hv a z]

end FairInventories
