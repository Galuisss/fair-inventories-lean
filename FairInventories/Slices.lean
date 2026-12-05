import FairInventories.Basic

namespace FairInventories

variable {G : Type*} [Fintype G]

def Grows (x : ℕ → ℕ) : Prop := ∀ B, ∃ N, ∀ j ≥ N, B ≤ x j

def OnSlice (k : ℕ → G → ℕ) (J : Set G) : Prop :=
  (∀ z ∈ J, Grows fun n => k n z) ∧ ∀ z ∉ J, ∀ n, k n z = k 0 z

/-- A single subsequence fixes every bounded coordinate and takes every other
coordinate to infinity. -/
theorem extract_slice (k : ℕ → G → ℕ) :
    ∃ (φ : ℕ → ℕ) (J : Set G), StrictMono φ ∧ OnSlice (k ∘ φ) J := by
  classical
  obtain ⟨g,hg⟩ := wellQuasiOrdered_le.exists_monotone_subseq k
  let seq (n : ℕ) := k (g n)
  let J : Set G := {z | ¬ BddAbove (Set.range (fun n => seq n z))}
  have growing (z : G) (hz : z ∈ J) : Grows fun n => seq n z := by
    intro M
    have h : ∃ n, M ≤ seq n z := by
      by_contra! hc
      apply hz
      exact ⟨M, fun _ ⟨n,hn⟩ => hn ▸ (hc n).le⟩
    obtain ⟨N,hN⟩ := h
    exact ⟨N,fun j hj => hN.trans (hg N j hj z)⟩
  have fixed (z : G) : ∃ N, z ∉ J → ∀ n ≥ N, seq n z = seq N z := by
    by_cases hz : z ∈ J
    · exact ⟨0,fun nh => (nh hz).elim⟩
    have hb : BddAbove (Set.range (fun n => seq n z)) := not_not.mp hz
    obtain ⟨N,hN⟩ := Nat.sSup_mem (Set.range_nonempty (fun n => seq n z)) hb
    exact ⟨N,fun _ n hn => le_antisymm ((le_csSup hb (Set.mem_range_self n)).trans_eq hN.symm) (hg _ _ hn z)⟩
  choose N hN using fixed
  let S := ∑ z, N z
  have hS (z) : N z ≤ S := Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)
  refine ⟨fun n => g (S+n), J, fun _ _ h => g.strictMono (Nat.add_lt_add_left h S), ?_, ?_⟩
  · intro z hz M
    obtain ⟨L,hL⟩ := growing z hz M
    exact ⟨L,fun j hj => hL (S+j) (by omega)⟩
  · intro z hz n
    change seq (S+n) z = seq (S+0) z
    exact (hN z hz _ ((hS z).trans (Nat.le_add_right _ _))).trans (hN z hz (S+0) (by simpa only [Nat.add_zero] using hS z)).symm

/-- Failure of sufficiency is witnessed on a slice with every selected stock growing. -/
theorem not_sufficient_iff_slice (P : (G → ℕ) → Prop) (H : Set G) :
    ¬ Sufficient P H ↔ ∃ k J, OnSlice k J ∧ H ⊆ J ∧ ∀ n, ¬ P (k n) := by
  classical
  constructor
  · intro hn
    unfold Sufficient at hn
    push Not at hn
    choose k hk hf using hn
    obtain ⟨φ,J,hφ,hJ⟩ := extract_slice k
    refine ⟨k ∘ φ,J,hJ,?_,fun n => hf _⟩
    intro z hz; by_contra h
    let N := k (φ 0) z + 1
    have hfix := hJ.2 z h N
    change k (φ N) z = k (φ 0) z at hfix
    have hlo := hk (φ N) z hz
    have hu : N ≤ φ N := hφ.id_le N
    dsimp [N] at hu hfix hlo
    omega
  · rintro ⟨k,J,hJ,hH,hfail⟩ ⟨M,hM⟩
    have gives (z : G) : ∃ N, z ∈ H → ∀ n ≥ N, M ≤ k n z := by
      by_cases h : z ∈ H
      · obtain ⟨N,hN⟩ := hJ.1 z (hH h) M
        exact ⟨N,fun _ => hN⟩
      · exact ⟨0,fun hz => (h hz).elim⟩
    choose N hn using gives
    let n := ∑ z, N z
    exact hfail n (hM _ fun z hz => hn z hz n
      (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)))

/-- From localization along each infinite sequence to a uniform bound on all
stocks outside one admissible face. -/
theorem bounded_outside_of_slice (P : (G → ℕ) → Prop) (Q : Set G → Prop)
    (hl : ∀ k J, OnSlice k J → (∀ n, ¬ P (k n)) → Q J) :
    ∃ L : ℕ, ∀ k, ¬ P k → ∃ J, Q J ∧ ∀ z ∉ J, k z ≤ L := by
  classical
  by_contra! hn
  choose k hf hk using hn
  obtain ⟨φ,J,hφ,hJ⟩ := extract_slice k
  have hQ := hl (k ∘ φ) J hJ fun n => hf _
  let L := ∑ z, k (φ 0) z
  obtain ⟨z,hz,hlarge⟩ := hk (φ L) J hQ
  have he := hJ.2 z hz L
  change k (φ L) z = k (φ 0) z at he
  have hle : k (φ 0) z ≤ L := Finset.single_le_sum (f := k (φ 0)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)
  have hφL : L ≤ φ L := hφ.id_le L
  omega

end FairInventories
