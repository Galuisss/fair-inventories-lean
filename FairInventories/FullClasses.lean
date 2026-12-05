import FairInventories.FullGridShift

namespace FairInventories

namespace FullSupport

noncomputable def bidSegment (δ θ bid : ℝ) : Option ℤ :=
  if bid = 0 then none else some (shiftedLabel δ θ bid)

noncomputable def segmentVector {A G : Type*} [DecidableEq G]
    (a : A → G → ℝ) (S : Finset G) (δ : ℝ) (θ : G → ℝ) (i : A) : G → Option ℤ :=
  fun z => if z ∈ S then bidSegment δ (θ z) (a i z) else none

noncomputable def classValues {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (S : Finset G) (δ : ℝ) (θ : G → ℝ) : Finset (G → Option ℤ) :=
  Finset.univ.image (segmentVector a S δ θ)

def ProfileClass {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (S : Finset G) (δ : ℝ) (θ : G → ℝ) :=
  ↥(classValues a S δ θ)

noncomputable instance {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (S : Finset G) (δ : ℝ) (θ : G → ℝ) :
    Fintype (ProfileClass a S δ θ) := by
  unfold ProfileClass
  infer_instance

noncomputable instance {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (S : Finset G) (δ : ℝ) (θ : G → ℝ) :
    DecidableEq (ProfileClass a S δ θ) := Classical.decEq _

noncomputable def classOf {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (S : Finset G) (δ : ℝ) (θ : G → ℝ) (i : A) : ProfileClass a S δ θ :=
  ⟨segmentVector a S δ θ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

theorem classOf_surjective {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (S : Finset G) (δ : ℝ) (θ : G → ℝ) :
    Function.Surjective (classOf a S δ θ) := by
  intro C
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp C.property
  exact ⟨i, Subtype.ext hi⟩

noncomputable instance {A G : Type*} [Fintype A] [Nonempty A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (S : Finset G) (δ : ℝ) (θ : G → ℝ) :
    Nonempty (ProfileClass a S δ θ) := ⟨classOf a S δ θ (Classical.arbitrary A)⟩

noncomputable instance {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (S : Finset G) (δ : ℝ) (θ : G → ℝ) (C : ProfileClass a S δ θ) :
    Nonempty {i : A // classOf a S δ θ i = C} := by
  obtain ⟨i, hi⟩ := classOf_surjective a S δ θ C
  exact ⟨⟨i, hi⟩⟩

theorem sum_class_sizes {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (S : Finset G) (δ : ℝ) (θ : G → ℝ) :
    (∑ C : ProfileClass a S δ θ, Fintype.card {i : A // classOf a S δ θ i = C}) = Fintype.card A := by
  classical
  simpa only [Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv (classOf a S δ θ))

theorem smallest_class_bound {C : Type*} [Fintype C] [Nontrivial C]
    (size : C → ℕ) {n : ℕ} (hsum : ∑ c, size c = n) :
    ∃ c₀ receiver, c₀ ≠ receiver ∧ (∀ c, size c₀ ≤ size c) ∧ 2 * size c₀ ≤ n := by
  classical
  obtain ⟨c₀, hc₀⟩ := Finite.exists_min size
  obtain ⟨receiver, hne⟩ := exists_ne c₀
  have hmem : receiver ∈ Finset.univ.erase c₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  have hreceiver := Finset.single_le_sum (f := size) (fun _ _ => Nat.zero_le _) hmem
  have htotal := Finset.sum_erase_add Finset.univ size (Finset.mem_univ c₀)
  refine ⟨c₀, receiver, Ne.symm hne, hc₀, ?_⟩
  have hmin := hc₀ receiver
  omega

theorem bidSegment_zero_iff {δ θ x y : ℝ} (h : bidSegment δ θ x = bidSegment δ θ y) :
    x = 0 ↔ y = 0 := by
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp_all [bidSegment]

theorem bidSegment_label_eq {δ θ x y : ℝ} (h : bidSegment δ θ x = bidSegment δ θ y)
    (hx : x ≠ 0) : shiftedLabel δ θ x = shiftedLabel δ θ y := by
  have hy : y ≠ 0 := fun hy => hx ((bidSegment_zero_iff h).mpr hy)
  simpa only [bidSegment, hx, hy, reduceIte, Option.some.injEq] using h

theorem bidSegment_eq_of_label_eq {δ θ x y : ℝ} (hδ : 0 < δ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxm : 0 < x → δ ≤ x) (hym : 0 < y → δ ≤ y)
    (hlabel : shiftedLabel δ θ x = shiftedLabel δ θ y) : bidSegment δ θ x = bidSegment δ θ y := by
  by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
  · simp [bidSegment, hx0, hy0]
  · have hp : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    have hd := same_label_diameter hδ hlabel
    rw [hx0, zero_sub, abs_neg, abs_of_pos hp] at hd
    linarith [hym hp]
  · have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hd := same_label_diameter hδ hlabel
    rw [hy0, sub_zero, abs_of_pos hp] at hd
    linarith [hxm hp]
  · simp only [bidSegment, hx0, hy0, reduceIte, hlabel]

theorem same_class_segment {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    {a : A → G → ℝ} {S : Finset G} {δ : ℝ} {θ : G → ℝ} {i j : A}
    (hclass : classOf a S δ θ i = classOf a S δ θ j) {z : G} (hz : z ∈ S) :
    bidSegment δ (θ z) (a i z) = bidSegment δ (θ z) (a j z) := by
  have hval := congrArg Subtype.val hclass
  have hz' := congrFun hval z
  simpa only [classOf, segmentVector, hz, reduceIte] using hz'

theorem same_class_support {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    {a : A → G → ℝ} {S : Finset G} {δ : ℝ} {θ : G → ℝ} {i j : A}
    (hclass : classOf a S δ θ i = classOf a S δ θ j) {z : G} (hz : z ∈ S)
    (hai : 0 ≤ a i z) (haj : 0 ≤ a j z) : (0 < a i z ↔ 0 < a j z) := by
  have hzero := bidSegment_zero_iff (same_class_segment hclass hz)
  constructor <;> intro hp
  · by_contra h
    have hj : a j z = 0 := by linarith
    have hi := hzero.mpr hj
    linarith
  · by_contra h
    have hi : a i z = 0 := by linarith
    have hj := hzero.mp hi
    linarith

theorem same_class_bid_diameter {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    {a : A → G → ℝ} {S : Finset G} {δ : ℝ} {θ : G → ℝ} {i j : A}
    (hδ : 0 < δ) (hclass : classOf a S δ θ i = classOf a S δ θ j)
    {z : G} (hz : z ∈ S) (hi : a i z ≠ 0) : |a i z - a j z| < δ :=
  same_label_diameter hδ (bidSegment_label_eq (same_class_segment hclass hz) hi)

theorem class_count_le {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (S : Finset G) (δ : ℝ) (θ : G → ℝ) :
    Fintype.card (ProfileClass a S δ θ) ≤ Fintype.card A := by
  classical
  exact Fintype.card_le_of_surjective (classOf a S δ θ) (classOf_surjective a S δ θ)

theorem different_class_witness {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    {a : A → G → ℝ} {S : Finset G} {δ : ℝ} {θ : G → ℝ} {i j : A}
    (hδ : 0 < δ) (ha : ∀ i z, 0 ≤ a i z)
    (hmin : ∀ i z, 0 < a i z → δ ≤ a i z)
    (hclass : classOf a S δ θ i ≠ classOf a S δ θ j) :
    ∃ z ∈ S, shiftedLabel δ (θ z) (a i z) ≠ shiftedLabel δ (θ z) (a j z) := by
  classical
  by_contra h
  push Not at h
  apply hclass
  apply Subtype.ext
  funext z
  by_cases hz : z ∈ S
  · have hs := bidSegment_eq_of_label_eq hδ (ha i z) (ha j z) (hmin i z) (hmin j z) (h z hz)
    simpa only [classOf, segmentVector, hz, reduceIte] using hs
  · simp [classOf, segmentVector, hz]

end FullSupport

end FairInventories
