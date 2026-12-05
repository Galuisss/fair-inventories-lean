import FairInventories.ProfileParameters
import FairInventories.Localization
import FairInventories.Charity

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G] [Nonempty A] [Nonempty G]

/-- Combine the two support cases to choose one type uniformly over all
outside stocks. A qualifying full-support column may be chosen by its sum. -/
theorem select_one_type (v : A → G → ℝ) (hv : ∀ i z, 0 ≤ v i z)
    (mixed : ∀ c, MixedColumn v c → Sufficient (FeasibleEFX v) {c})
    (full : ∀ c, (∀ i, 0 < v i c) →
      (∀ z, (∃ i, 0 < v i z) → ∃ i, v i c ≤ v i z) → Sufficient (FeasibleEFX v) {c}) :
    ∃ c, Sufficient (FeasibleEFX v) {c} := by
  classical
  by_cases h : ∃ c, MixedColumn v c
  · obtain ⟨c,hc⟩ := h; exact ⟨c,mixed c hc⟩
  have hfull (z) (hz : ∃ i, 0 < v i z) (i) : 0 < v i z := by
    by_contra! hn
    exact h ⟨z,hz,i,le_antisymm hn (hv i z)⟩
  by_cases live : ∃ z i, 0 < v i z
  · obtain ⟨c,hc,hprice⟩ := choose_full_column v hv live hfull
    exact ⟨c,full c hc hprice⟩
  · let c : G := Classical.arbitrary G
    let a : A := Classical.arbitrary A
    have zero (i z) : v i z = 0 := le_antisymm (not_lt.mp (fun hh => live ⟨z,i,hh⟩)) (hv i z)
    exact ⟨c,0,fun k _ => feasibleEFX_of_zero_row v k a (zero a) hv⟩

end FairInventories
