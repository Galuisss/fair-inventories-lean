import FairInventories.FullGreedyTrace

namespace FairInventories

namespace FullSupport

theorem redistribute_low_pool {C T : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
    (price : T → ℝ) (x₀ x : C → ℝ) (pool : List T) (old : C → Multiset T)
    (htrace : GreedyTrace price x₀ pool x old) (w : C) (hw : ∀ i, x w ≤ x i)
    (horder : pool.Pairwise fun g g' => price g' ≤ price g)
    (hpos : ∀ g ∈ pool, 0 ≤ price g)
    (charge : C → ℝ) {E : ℝ}
    (hcharge : ∀ i, x i ≤ x w + 1 / 4 → 0 ≤ charge i ∧ charge i ≤ E) :
    ∃ (y : C → ℝ) (alloc : C → Multiset T),
      (∑ i, alloc i) = ∑ i, old i ∧
      (∀ i, y i = x₀ i + (alloc i |>.map price |>.sum) +
        (if x i ≤ x w + 1 / 4 then charge i else 0)) ∧
      (∀ i, ¬x i ≤ x w + 1 / 4 → alloc i = old i ∧ y i = x i) ∧
      (∀ i, x i ≤ x w + 1 / 4 → x w ≤ y i ∧ y i ≤ x w + 1 / 4 + E) ∧
      (∀ i g, g ∈ alloc i →
        (x i ≤ x w + 1 / 4 →
          (∀ j, x j ≤ x w + 1 / 4 → y i ≤ y j + price g) ∧ y i ≤ x w + E + price g) ∧
        (¬x i ≤ x w + 1 / 4 → y i ≤ x w + price g)) := by
  classical
  let I : Set C := {i | x i ≤ x w + 1 / 4}
  have hwI : w ∈ I := by dsimp [I]; linarith
  have : Nonempty I := ⟨⟨w, hwI⟩⟩
  obtain ⟨items, holdTrace, hsub⟩ := htrace.restrict I
  obtain ⟨newY, newAlloc, hnewTrace⟩ := GreedyTrace.exists price (fun i : I => x₀ i + charge i) items
  let y (i : C) : ℝ := if hi : i ∈ I then newY ⟨i, hi⟩ else x i
  let alloc (i : C) : Multiset T := if hi : i ∈ I then newAlloc ⟨i, hi⟩ else old i
  have hperturb := holdTrace.toRun.perturbation_bounds hnewTrace.toRun
    (fun i : I => by
      have hc := hcharge i i.property
      constructor <;> linarith [hc.1, hc.2])
  have hrange (i : I) : x w ≤ newY i ∧ newY i ≤ x w + 1 / 4 + E :=
    dominated_range hperturb.1 hperturb.2
      (fun j : I => ⟨hw j, j.property⟩) i
  obtain ⟨nearMin, hnearMin⟩ := dominated_minimum (⟨w, hwI⟩ : I) hperturb.2 rfl
  have hIorder : items.Pairwise fun g g' => price g' ≤ price g := horder.sublist hsub
  have hIpos : ∀ g ∈ items, 0 ≤ price g := fun g hg => hpos g (hsub.subset hg)
  have hstockI : (∑ i : I, newAlloc i) = ∑ i : I, old i := by
    exact hnewTrace.stock.trans holdTrace.stock.symm
  have hstock : (∑ i, alloc i) = ∑ i, old i := by
    calc
      _ = (∑ i : I, alloc i) + ∑ i : {a : C // a ∉ I}, alloc i :=
        (Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ I) alloc).symm
      _ = (∑ i : I, newAlloc i) + ∑ i : {a : C // a ∉ I}, old i := by
        congr 1
        · exact Finset.sum_congr rfl fun i _ => by simp [alloc, i.property]
        · exact Finset.sum_congr rfl fun i _ => by simp [alloc, i.property]
      _ = (∑ i : I, old i) + ∑ i : {a : C // a ∉ I}, old i := by rw [hstockI]
      _ = _ := Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ I) old
  refine ⟨y, alloc, hstock, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ I
    · have hscore := hnewTrace.scores (⟨i, hi⟩ : I)
      simp only [y, alloc, hi, reduceDIte]
      have hl : x i ≤ x w + 1 / 4 := hi
      rw [ite_eq_left hl]
      linarith
    · simp only [y, alloc, hi, reduceDIte]
      have hl : ¬x i ≤ x w + 1 / 4 := hi
      rw [ite_eq_right hl, add_zero]
      exact htrace.scores i
  · intro i hi
    have hiI : i ∉ I := hi
    simp [y, alloc, hiI]
  · intro i hi
    have hiI : i ∈ I := hi
    simpa only [y, hiI, reduceDIte] using hrange (⟨i, hiI⟩ : I)
  · intro i g hg
    constructor
    · intro hi
      have hiI : i ∈ I := hi
      have hmem : g ∈ newAlloc (⟨i, hiI⟩ : I) := by simpa [alloc, hiI] using hg
      have hitem := hnewTrace.item_bound hIorder hIpos (⟨i, hiI⟩ : I) g hmem
      constructor
      · intro j hj
        have hjI : j ∈ I := hj
        simpa only [y, hiI, hjI, reduceDIte] using hitem (⟨j, hjI⟩ : I)
      · have hiNear := hitem nearMin
        simp only [y, hiI, reduceDIte]
        linarith
    · intro hi
      have hiI : i ∉ I := hi
      have hmem : g ∈ old i := by simpa [alloc, hiI] using hg
      have hitem := htrace.item_bound horder hpos i g hmem w
      simpa only [y, hiI, reduceDIte] using hitem

end FullSupport

end FairInventories
