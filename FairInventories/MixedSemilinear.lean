import FairInventories.Localization
import FairInventories.MixedGeneral

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G]

theorem feasibleEFX_semilinear_of_restricted_mixed [Nonempty A]
    (v : A → G → ℝ) (hv : ∀ a z, 0 ≤ v a z)
    (mixed : ∀ (H : Finset G) (c : H), MixedColumn (fun a => restrictRow H (v a)) c →
      Sufficient (FeasibleEFX (fun a => restrictRow H (v a))) {c}) :
    IsSemilinearSet {k | FeasibleEFX v k} ∧ IsSemilinearSet {k | ¬ FeasibleEFX v k} := by
  classical
  let H := Finset.univ.filter fun z => ∃ a, 0 < v a z
  have hout (a : A) (z : G) (hz : z ∉ H) : v a z = 0 := by
    have hn : ¬∃ a, 0 < v a z := by simpa [H] using hz
    exact le_antisymm (not_lt.mp (fun hp => hn ⟨a, hp⟩)) (hv a z)
  have hnonneg (a : A) (z : H) : 0 ≤ restrictRow H (v a) z := hv a z
  have hlive (z : H) : ∃ a, 0 < restrictRow H (v a) z := (Finset.mem_filter.mp z.property).2
  obtain ⟨hgood, hbad⟩ := semilinear_of_mixed_sufficiency (fun a => restrictRow H (v a))
    hnonneg hlive (mixed H)
  refine ⟨semilinear_of_restrict_zero H v hout hgood, ?_⟩
  convert hbad.preimage (restrictStockHom H) using 1
  ext k
  exact not_congr (feasibleEFX_restrict_zero H v k hout)

theorem feasibleEFX_iff_zero_of_isEmpty [IsEmpty A] (v : A → G → ℝ) (k : G → ℕ) :
    FeasibleEFX v k ↔ k = 0 := by
  constructor
  · rintro ⟨x, hc, _⟩
    ext z
    simpa using (hc z).symm
  · rintro rfl
    refine ⟨0, ?_, ?_⟩
    · intro z; simp
    · intro a; exact isEmptyElim a

theorem feasibleEFX_semilinear (v : A → G → ℝ) (hv : ∀ a z, 0 ≤ v a z) :
    IsSemilinearSet {k | FeasibleEFX v k} ∧ IsSemilinearSet {k | ¬ FeasibleEFX v k} := by
  classical
  by_cases hA : Nonempty A
  · letI : Nonempty A := hA
    exact feasibleEFX_semilinear_of_restricted_mixed v hv (fun H c hm =>
      mixed_type_sufficient (fun a => restrictRow H (v a)) (fun a z => hv a z) c hm)
  · letI : IsEmpty A := ⟨fun a => hA ⟨a⟩⟩
    have hg : {k | FeasibleEFX v k} = ({0} : Set (G → ℕ)) := by
      ext k
      simp only [feasibleEFX_iff_zero_of_isEmpty, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    have hb : {k | ¬ FeasibleEFX v k} = ({0} : Set (G → ℕ))ᶜ := by
      ext k
      simp only [feasibleEFX_iff_zero_of_isEmpty, Set.mem_ofPred_eq, Set.mem_compl_iff,
        Set.mem_singleton_iff]
    rw [hg, hb]
    exact ⟨IsSemilinearSet.singleton 0, (IsSemilinearSet.singleton 0).compl⟩

end FairInventories
