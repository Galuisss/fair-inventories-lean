import FairInventories.FullGreedy

namespace FairInventories

namespace FullSupport

inductive GreedyTrace {C T : Type*} [DecidableEq C] (price : T → ℝ) :
    (C → ℝ) → List T → (C → ℝ) → (C → Multiset T) → Prop
  | nil (x : C → ℝ) : GreedyTrace price x [] x (fun _ => 0)
  | step {x y : C → ℝ} {g : T} {gs : List T} {alloc : C → Multiset T}
      (i : C) (hi : ∀ j, x i ≤ x j)
      (rest : GreedyTrace price (Function.update x i (x i + price g)) gs y alloc) :
      GreedyTrace price x (g :: gs) y (Function.update alloc i (alloc i + {g}))

theorem GreedyTrace.exists {C T : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
    (price : T → ℝ) (x : C → ℝ) (gs : List T) : ∃ y alloc, GreedyTrace price x gs y alloc := by
  induction gs generalizing x with
  | nil => exact ⟨x, _, GreedyTrace.nil x⟩
  | cons g gs ih =>
    obtain ⟨i, hi⟩ := Finite.exists_min x
    obtain ⟨y, alloc, h⟩ := ih (Function.update x i (x i + price g))
    exact ⟨y, _, GreedyTrace.step i hi h⟩

theorem GreedyTrace.toRun {C T : Type*} [DecidableEq C]
    {price : T → ℝ} {x y : C → ℝ} {gs : List T} {alloc : C → Multiset T}
    (h : GreedyTrace price x gs y alloc) : GreedyRun x (gs.map price) y := by
  induction h with
  | nil x => exact GreedyRun.nil x
  | step i hi h ih => exact GreedyRun.step i hi ih

theorem GreedyTrace.scores {C T : Type*} [DecidableEq C]
    {price : T → ℝ} {x y : C → ℝ} {gs : List T} {alloc : C → Multiset T}
    (h : GreedyTrace price x gs y alloc) : ∀ i, y i = x i + (alloc i |>.map price |>.sum) := by
  induction h with
  | nil x => simp
  | @step x y g gs alloc i hi h ih =>
    intro j
    by_cases hj : j = i
    · subst j
      have hs := ih i
      simpa [Multiset.map_add, Multiset.sum_add, add_assoc, add_comm, add_left_comm] using hs
    · simpa [hj] using ih j

theorem sum_update_add {C M : Type*} [Fintype C] [DecidableEq C] [AddCommMonoid M]
    (f : C → M) (i : C) (b : M) :
    (∑ j, Function.update f i (f i + b) j) = (∑ j, f j) + b := by
  have hother : (∑ j ∈ Finset.univ.erase i, Function.update f i (f i + b) j) =
      ∑ j ∈ Finset.univ.erase i, f j := by
    exact Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  calc
    _ = (∑ j ∈ Finset.univ.erase i, Function.update f i (f i + b) j) +
        Function.update f i (f i + b) i := (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
    _ = (∑ j ∈ Finset.univ.erase i, f j) + (f i + b) := by rw [hother, Function.update_self]
    _ = ((∑ j ∈ Finset.univ.erase i, f j) + f i) + b := by ac_rfl
    _ = _ := by rw [Finset.sum_erase_add _ _ (Finset.mem_univ i)]

theorem GreedyTrace.stock {C T : Type*} [Fintype C] [DecidableEq C]
    {price : T → ℝ} {x y : C → ℝ} {gs : List T} {alloc : C → Multiset T}
    (h : GreedyTrace price x gs y alloc) : (∑ i, alloc i) = (gs : Multiset T) := by
  induction h with
  | nil x => simp
  | step i hi h ih =>
    rw [sum_update_add, ih]
    rw [add_comm]
    exact Multiset.singleton_add _ _

theorem GreedyTrace.restrict {C T : Type*} [DecidableEq C]
    {price : T → ℝ} {x y : C → ℝ} {gs : List T} {alloc : C → Multiset T}
    (h : GreedyTrace price x gs y alloc) (I : Set C) :
    ∃ items : List T,
      GreedyTrace price (fun i : I => x i) items (fun i : I => y i) (fun i : I => alloc i) ∧
      items.Sublist gs := by
  classical
  induction h with
  | nil x => exact ⟨[], GreedyTrace.nil _, List.Sublist.refl _⟩
  | @step x y g gs alloc i hi h ih =>
    obtain ⟨items, hitems, hsub⟩ := ih
    by_cases hiI : i ∈ I
    · let i' : I := ⟨i, hiI⟩
      have hx : (fun a : I => Function.update x i (x i + price g) a) =
          Function.update (fun a : I => x a) i' (x i + price g) := by
        funext a
        by_cases ha : a = i'
        · subst a; simp [i']
        · have hva : (a : C) ≠ i := fun ha' => ha (Subtype.ext ha')
          simp [ha, hva]
      have ha : (fun a : I => Function.update alloc i (alloc i + {g}) a) =
          Function.update (fun a : I => alloc a) i' (alloc i + {g}) := by
        funext a
        by_cases ha : a = i'
        · subst a; simp [i']
        · have hva : (a : C) ≠ i := fun ha' => ha (Subtype.ext ha')
          simp [ha, hva]
      rw [hx] at hitems
      refine ⟨g :: items, ?_, ?_⟩
      · rw [ha]
        exact GreedyTrace.step i' (fun j => hi j) hitems
      · exact List.Sublist.cons_cons g hsub
    · have hx : (fun a : I => Function.update x i (x i + price g) a) = fun a : I => x a := by
        funext a
        have ha : (a : C) ≠ i := fun ha => hiI (ha ▸ a.property)
        exact Function.update_of_ne ha _ _
      have ha : (fun a : I => Function.update alloc i (alloc i + {g}) a) = fun a : I => alloc a := by
        funext a
        have ha : (a : C) ≠ i := fun ha => hiI (ha ▸ a.property)
        exact Function.update_of_ne ha _ _
      refine ⟨items, ?_, ?_⟩
      · simpa only [hx, ha] using hitems
      · exact List.Sublist.cons g hsub

theorem GreedyTrace.item_bound {C T : Type*} [DecidableEq C]
    {price : T → ℝ} {x y : C → ℝ} {gs : List T} {alloc : C → Multiset T}
    (h : GreedyTrace price x gs y alloc)
    (horder : gs.Pairwise fun g g' => price g' ≤ price g)
    (hpos : ∀ g ∈ gs, 0 ≤ price g) :
    ∀ i g, g ∈ alloc i → ∀ j, y i ≤ y j + price g := by
  induction h with
  | nil x => simp
  | @step x y g gs alloc i hi h ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp horder
    have htailpos : ∀ g ∈ gs, 0 ≤ price g := fun g hg => hpos g (by simp [hg])
    intro a g' hg' j
    by_cases ha : a = i
    · subst a
      rw [Function.update_self, Multiset.mem_add] at hg'
      obtain hg' | hg' := hg'
      · exact ih htail htailpos i g' hg' j
      · have hg'eq : g' = g := by simpa using hg'
        subst g'
        apply h.toRun.inserted_bound i hi (hpos g (by simp))
        intro p hp
        obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hp
        exact ⟨htailpos g' hg', hhead g' hg'⟩
    · rw [Function.update_of_ne ha] at hg'
      exact ih htail htailpos a g' hg' j

theorem util_count_multiset {G : Type*} [Fintype G] [DecidableEq G]
    (price : G → ℝ) (items : Multiset G) :
    util price (fun z => items.count z) = (items.map price).sum := by
  induction items using Multiset.induction_on with
  | empty => simp [util]
  | @cons g items ih =>
    have hcount : (fun z => (g ::ₘ items).count z) =
        (fun z => items.count z) + Pi.single g 1 := by
      funext z
      by_cases hz : z = g
      · subst z; simp
      · simp [hz]
    rw [hcount, util_add, ih]
    simp [util, Pi.single_apply, add_comm]

theorem GreedyTrace.complete {C G : Type*} [Fintype C] [DecidableEq C]
    [Fintype G] [DecidableEq G]
    {price : G → ℝ} {x y : C → ℝ} {gs : List G} {alloc : C → Multiset G}
    (h : GreedyTrace price x gs y alloc) :
    Complete (fun i z => (alloc i).count z) (fun z => gs.count z) := by
  intro z
  have ht := congrArg (Multiset.count z) h.stock
  simpa only [Multiset.count_sum', Multiset.coe_count] using ht

end FullSupport

end FairInventories
