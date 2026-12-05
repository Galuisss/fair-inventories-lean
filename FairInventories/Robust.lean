import FairInventories.Basic
import FairInventories.Slices

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G]

/-- EFX comparisons that will continue to hold after adding common rounds on J. -/
def Robust (v : A → G → ℝ) (J : Set G) (x : A → G → ℕ) : Prop :=
  ∀ a b z, 0 < x b z ∨ z ∈ J → util (v a) (x b) - v a z ≤ util (v a) (x a)

omit [Fintype A] in
theorem Robust.efx {v : A → G → ℝ} {J : Set G} {x : A → G → ℕ} (h : Robust v J x) :
    EFX v x := fun i j z hz => h i j z (Or.inl hz)

omit [Fintype A] in
theorem Robust.rounds {v : A → G → ℝ} {J : Set G} {x : A → G → ℕ} (h : Robust v J x)
    (r : G → ℕ) (hr : ∀ z ∉ J, r z = 0) : Robust v J (fun a => x a + r) := by
  intro i j z hz
  have prev : 0 < x j z ∨ z ∈ J := by
    by_cases hJ : z ∈ J
    · exact Or.inr hJ
    · simpa [hJ,hr z hJ] using hz
  simpa only [util_add, add_sub_right_comm, add_le_add_iff_right] using h i j z prev

/-- To cover a fixed outside slice, one robust allocation per residue on J suffices. -/
theorem robust_inventory_bound [Nonempty A] [DecidableEq G] (v : A → G → ℝ) (J : Set G) (F : G → ℕ)
    (X : (G → Fin (Fintype.card A)) → A → G → ℕ)
    (hx : ∀ r, Robust v J (X r)) (hc : ∀ r z, z ∈ J → (∑ a, X r a z) % Fintype.card A = r z)
    (hf : ∀ r z, z ∉ J → ∑ a, X r a z = F z) (k : G → ℕ)
    (hk : ∀ z ∈ J, (∑ r, ∑ j, ∑ a, X r a j) ≤ k z) (ho : ∀ z ∉ J, k z = F z) : FeasibleEFX v k := by
  classical
  let T (r : G → Fin (Fintype.card A)) (z : G) := ∑ a, X r a z
  let M := ∑ r, ∑ z, T r z
  have hB r z : T r z ≤ M := le_trans
    (Finset.single_le_sum (f := T r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z))
    (Finset.single_le_sum (f := fun r => ∑ z, T r z) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
  let n := Fintype.card A
  let r (z : G) : Fin n := ⟨k z % n, Nat.mod_lt _ Fintype.card_pos⟩
  let rounds (z : G) := if z ∈ J then k z / n - T r z / n else 0
  have htot (z : G) : T r z + n * rounds z = k z := by
    by_cases hz : z ∈ J
    · have hle := (hB r z).trans (hk z hz)
      have hm : T r z % n = k z % n := hc r z hz
      have h1 := Nat.mod_add_div (k z) n
      have h2 := Nat.mod_add_div (T r z) n
      have h3 := Nat.mul_le_mul_left n (Nat.div_le_div_right (c := n) hle)
      simp only [rounds,ite_eq_left hz,Nat.mul_sub]
      omega
    · simpa [T,rounds,hz,ho z hz] using hf r z hz
  refine ⟨fun a => X r a + rounds, ?_, ((hx r).rounds rounds (by intro z hz; simp [rounds,hz])).efx⟩
  intro z
  simpa [T,n,Finset.sum_add_distrib] using htot z

theorem eventual_efx_on_slice [Nonempty A] (v : A → G → ℝ) (J : Set G) (F : G → ℕ)
    (cert : ∀ r : G → Fin (Fintype.card A), ∃ x : A → G → ℕ, Robust v J x ∧
      (∀ z ∈ J, (∑ a, x a z) % Fintype.card A = r z) ∧
      ∀ z ∉ J, ∑ a, x a z = F z) :
    ∃ M : ℕ, ∀ k, (∀ z ∈ J, M ≤ k z) → (∀ z ∉ J, k z = F z) → FeasibleEFX v k := by
  classical
  choose X hx hc hf using cert
  exact ⟨_,robust_inventory_bound v J F X hx hc hf⟩

theorem OnSlice.cannot_fail {v : A → G → ℝ} {k : ℕ → G → ℕ} {J : Set G}
    (h : OnSlice k J)
    (ht : ∃ M : ℕ, ∀ l, (∀ z ∈ J, M ≤ l z) → (∀ z ∉ J, l z = k 0 z) → FeasibleEFX v l) :
    ∃ n, FeasibleEFX v (k n) := by
  classical
  obtain ⟨M,hM⟩ := ht
  have ex (z : G) : ∃ N, z ∈ J → ∀ n ≥ N, M ≤ k n z := by
    by_cases hz : z ∈ J
    · obtain ⟨N,hN⟩ := h.1 z hz M; exact ⟨N,fun _ => hN⟩
    · exact ⟨0,fun h' => (hz h').elim⟩
  choose N hN using ex
  let n := ∑ z, N z
  exact ⟨n,hM _ (fun z hz => hN z hz _ (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ z))) (fun z hz => h.2 z hz n)⟩

end FairInventories
