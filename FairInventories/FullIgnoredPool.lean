import FairInventories.Unenvied
import FairInventories.MixedAdditions

namespace FairInventories.FullSupport

variable {A G : Type*} [Fintype A] [Fintype G]

theorem feasibleEFX_add_ignored_pool (a : A → G → ℝ) (ha : ∀ i z, 0 ≤ a i z)
    (y : A → G → ℕ) (k₀ ignored : G → ℕ) (I : Set A) (hne : I.Nonempty)
    (hcomplete : Complete y k₀) (hfair : EFX a y)
    (hignore : ∀ i ∈ I, ∀ z, 0 < ignored z → a i z = 0)
    (hcross : ∀ i ∉ I, ∀ j ∈ I, util (a i) (y j + ignored) ≤ util (a i) (y i)) :
    FeasibleEFX a (k₀ + ignored) := by
  classical
  let T := {i : A // i ∈ I}
  obtain ⟨i₀, hi₀⟩ := hne
  letI : Nonempty T := ⟨⟨i₀, hi₀⟩⟩
  obtain ⟨σ, hown, sink, hunenvied⟩ := unenvied_permutation (fun i j : T => util (a i.val) (y j.val))
  let π : Equiv.Perm A := Equiv.Perm.ofSubtype σ
  let receiver : A := sink.val
  have hreceiver : receiver ∈ I := sink.property
  have hπ (i : A) (hi : i ∈ I) : π i = (σ ⟨i, hi⟩).val := Equiv.Perm.ofSubtype_apply_of_mem σ hi
  have hπid (i : A) (hi : i ∉ I) : π i = i := Equiv.Perm.ofSubtype_apply_of_not_mem σ hi
  have hbetter (i : A) : util (a i) (y i) ≤ util (a i) (y (π i)) := by
    by_cases hi : i ∈ I
    · rw [hπ i hi]
      exact hown ⟨i, hi⟩
    · rw [hπid i hi]
  have hsink (i : A) (hi : i ∈ I) :
      util (a i) (y (π receiver)) ≤ util (a i) (y (π i)) := by
    rw [hπ receiver hreceiver, hπ i hi]
    exact hunenvied ⟨i, hi⟩
  let x : A → G → ℕ := fun i => y (π i) + if i = receiver then ignored else 0
  have hutil (i : A) (hi : i ∈ I) (j : A) : util (a i) (x j) = util (a i) (y (π j)) := by
    have hz : util (a i) ignored = 0 := util_eq_of_zero_support (hignore i hi)
    by_cases hj : j = receiver <;> simp [x, hj, util_add, hz]
  have hout (i : A) (hi : i ∉ I) : x i = y i := by
    have hn : i ≠ receiver := fun he => hi (he ▸ hreceiver)
    simp [x, hπid i hi, hn]
  have hnotReceiver (j : A) (hj : j ≠ receiver) : x j = y (π j) := by simp [x, hj]
  refine ⟨x, ?_, ?_⟩
  · intro z
    have ht : ∀ i, (if i = receiver then ignored else 0) z = if i = receiver then ignored z else 0 := by
      intro i; by_cases hi : i = receiver <;> simp [hi]
    simp only [x, Pi.add_apply, Finset.sum_add_distrib, ht]
    rw [Equiv.sum_comp π (fun i => y i z), hcomplete z]
    simp
  · intro i j z hz
    by_cases hi : i ∈ I
    · rw [hutil i hi j, hutil i hi i]
      by_cases hold : 0 < y (π j) z
      · exact (hfair i (π j) z hold).trans (hbetter i)
      · have hj : j = receiver := by
          by_contra hn
          rw [hnotReceiver j hn] at hz
          exact hold hz
        have htail : 0 < ignored z := by
          subst j
          change 0 < y (π receiver) z + (if receiver = receiver then ignored else 0) z at hz
          simp only [ite_true] at hz
          omega
        rw [hj, hignore i hi z htail, sub_zero]
        exact hsink i hi
    · rw [hout i hi]
      by_cases hj : j = receiver
      · subst j
        have hπmem : π receiver ∈ I := by
          rw [hπ receiver hreceiver]
          exact (σ ⟨receiver, hreceiver⟩).property
        have ht := (sub_le_self (util (a i) (y (π receiver) + ignored)) (ha i z)).trans
          (hcross i hi (π receiver) hπmem)
        simpa only [x, ite_true] using ht
      · rw [hnotReceiver j hj]
        apply hfair i (π j) z
        rwa [hnotReceiver j hj] at hz

end FairInventories.FullSupport
