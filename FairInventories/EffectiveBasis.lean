import FairInventories.Basis

namespace FairInventories
namespace EffectiveBasis

open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- Coordinates outside `H` are fixed. -/
def OnSlice (H : Finset G) (fixed x : G → ℕ) : Prop := ∀ z, z ∉ H → x z = fixed z

def SliceNonempty (P : (G → ℕ) → Prop) (H : Finset G) (fixed : G → ℕ) : Prop :=
  ∃ x, P x ∧ OnSlice H fixed x

/-- A finite-coordinate diagonal inside a slice. -/
def diagonal (H : Finset G) (fixed : G → ℕ) (m : ℕ) : G → ℕ :=
  fun z => if z ∈ H then m else fixed z

theorem diagonal_onSlice (H : Finset G) (fixed : G → ℕ) (m : ℕ) :
    OnSlice H fixed (diagonal H fixed m) := by intro z hz; simp [diagonal, hz]

theorem diagonal_exists {P : (G → ℕ) → Prop}
    (hmono : ∀ {x y}, x ≤ y → P x → P y) {H : Finset G} {fixed : G → ℕ}
    (h : SliceNonempty P H fixed) : ∃ m, P (diagonal H fixed m) := by
  obtain ⟨x, hx, hs⟩ := h
  refine ⟨∑ z, x z, hmono (fun z => ?_) hx⟩
  by_cases hz : z ∈ H
  · simpa [diagonal, hz] using Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)
  · simp [diagonal, hz, hs z hz]

/-- Recursive orthant cover. Every recursive call fixes one previously free coordinate. -/
def sliceCover (P : (G → ℕ) → Prop) [DecidablePred P]
    (hmono : ∀ {x y}, x ≤ y → P x → P y)
    (decSlice : ∀ H fixed, Decidable (SliceNonempty P H fixed))
    (H : Finset G) (fixed : G → ℕ) : Finset (G → ℕ) :=
  letI := decSlice H fixed
  if hs : SliceNonempty P H fixed then
    let m := Nat.find (diagonal_exists hmono hs)
    insert (diagonal H fixed m)
      (H.attach.biUnion fun j => (Finset.range m).biUnion fun b =>
        sliceCover P hmono decSlice (H.erase j.1) (Function.update fixed j.1 b))
  else ∅
termination_by H.card
decreasing_by exact Finset.card_erase_lt_of_mem j.2

theorem onSlice_of_smaller {H : Finset G} {fixed x : G → ℕ} {z : G} (hz : z ∈ H) (b : ℕ)
    (hx : OnSlice (H.erase z) (Function.update fixed z b) x) : OnSlice H fixed x := by
  intro t ht
  have htz : t ≠ z := by intro he; exact ht (he ▸ hz)
  simpa [Function.update_of_ne htz] using hx t (by simp [ht])

/-- Soundness and completeness of the recursively computed orthant cover. -/
theorem sliceCover_spec (P : (G → ℕ) → Prop) [DecidablePred P]
    (hmono : ∀ {x y}, x ≤ y → P x → P y)
    (decSlice : ∀ H fixed, Decidable (SliceNonempty P H fixed))
    (H : Finset G) (fixed : G → ℕ) :
    (∀ b ∈ sliceCover P hmono decSlice H fixed, P b ∧ OnSlice H fixed b) ∧
    (∀ x, P x → OnSlice H fixed x → ∃ b ∈ sliceCover P hmono decSlice H fixed, b ≤ x) := by
  induction H using Finset.strongInductionOn generalizing fixed with
  | _ H ih =>
    rw [sliceCover]
    letI := decSlice H fixed
    by_cases hs : SliceNonempty P H fixed
    · simp only [hs, dite_true]
      let m := Nat.find (diagonal_exists hmono hs)
      have hm : P (diagonal H fixed m) := Nat.find_spec (diagonal_exists hmono hs)
      constructor
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact ⟨hm, diagonal_onSlice H fixed m⟩
        · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hb
          obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hj
          have hb := (ih (H.erase j.1) (Finset.erase_ssubset j.2) (Function.update fixed j.1 r)).1 b hr
          exact ⟨hb.1, onSlice_of_smaller j.2 r hb.2⟩
      · intro x hx hsx
        by_cases hle : diagonal H fixed m ≤ x
        · exact ⟨diagonal H fixed m, Finset.mem_insert_self _ _, hle⟩
        · have hex : ∃ z, x z < diagonal H fixed m z := by
            simpa only [Pi.le_def, not_forall, not_le] using hle
          obtain ⟨z, hz⟩ := hex
          have hzH : z ∈ H := by
            by_contra hn
            have he := hsx z hn
            simp [diagonal, hn, he] at hz
          have hzm : x z < m := by simpa [diagonal, hzH] using hz
          have hsub : OnSlice (H.erase z) (Function.update fixed z (x z)) x := by
            intro t ht
            by_cases htz : t = z
            · subst t; simp
            · have htH : t ∉ H := by simpa [Finset.mem_erase, htz] using ht
              simpa [Function.update_of_ne htz] using hsx t htH
          obtain ⟨b, hb, hbx⟩ := (ih (H.erase z) (Finset.erase_ssubset hzH)
            (Function.update fixed z (x z))).2 x hx hsub
          refine ⟨b, Finset.mem_insert_of_mem ?_, hbx⟩
          apply Finset.mem_biUnion.mpr
          refine ⟨⟨z, hzH⟩, Finset.mem_attach _ _, Finset.mem_biUnion.mpr ?_⟩
          exact ⟨x z, Finset.mem_range.mpr hzm, hb⟩
    · simp only [hs, dite_false]
      constructor
      · simp
      · intro x hx hsx
        exact (hs ⟨x, hx, hsx⟩).elim

/-- Remove points dominated by another member of a finite cover. -/
def prune (B : Finset (G → ℕ)) : Finset (G → ℕ) :=
  B.filter fun b => ∀ a ∈ B, a ≤ b → b ≤ a

theorem prune_iff_minimal (P : (G → ℕ) → Prop) (B : Finset (G → ℕ))
    (hsound : ∀ b ∈ B, P b) (hcover : ∀ x, P x → ∃ b ∈ B, b ≤ x) (x : G → ℕ) :
    x ∈ prune B ↔ Minimal P x := by
  constructor
  · intro hx
    obtain ⟨hxB, hxmin⟩ := Finset.mem_filter.mp hx
    refine ⟨hsound x hxB, fun y hy hyx => ?_⟩
    obtain ⟨b, hbB, hby⟩ := hcover y hy
    exact (hxmin b hbB (hby.trans hyx)).trans hby
  · intro hx
    obtain ⟨b, hbB, hbx⟩ := hcover x hx.1
    have hxb := hx.2 (hsound b hbB) hbx
    have hbeq : b = x := le_antisymm hbx hxb
    apply Finset.mem_filter.mpr
    refine ⟨hbeq ▸ hbB, fun y hy hyx => hx.2 (hsound y hy) hyx⟩

/-- A terminating exact Dickson-basis algorithm from decidable emptiness of coordinate slices. -/
def minimalBasis (P : (G → ℕ) → Prop) [DecidablePred P]
    (hmono : ∀ {x y}, x ≤ y → P x → P y)
    (decSlice : ∀ H fixed, Decidable (SliceNonempty P H fixed)) : Finset (G → ℕ) :=
  prune (sliceCover P hmono decSlice Finset.univ 0)

theorem minimalBasis_spec (P : (G → ℕ) → Prop) [DecidablePred P]
    (hmono : ∀ {x y}, x ≤ y → P x → P y)
    (decSlice : ∀ H fixed, Decidable (SliceNonempty P H fixed)) (x : G → ℕ) :
    x ∈ minimalBasis P hmono decSlice ↔ Minimal P x := by
  have hs := sliceCover_spec P hmono decSlice Finset.univ 0
  exact prune_iff_minimal P _ (fun b hb => (hs.1 b hb).1)
    (fun y hy => hs.2 y hy (fun z hz => (hz (Finset.mem_univ z)).elim)) x

end EffectiveBasis
end FairInventories
