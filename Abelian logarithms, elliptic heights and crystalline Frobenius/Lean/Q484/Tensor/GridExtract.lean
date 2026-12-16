import Mathlib

namespace Q484.Tensor

/-- Lines 335–344 and 797–809. Restriction keeps the actual signed integers,
so tests and magnitude bounds at those points transfer without translation. -/
theorem gridExtract {Place V : Type*} (s : Finset Place)
    (grid : Place → V → Finset ℤ) (L : ℕ)
    (hcard : ∀ v ∈ s, ∀ u, L ≤ (grid v u).card) :
    ∃ node : Place → V → Fin L → ℤ,
      (∀ v ∈ s, ∀ u, Function.Injective (node v u)) ∧
      (∀ v ∈ s, ∀ u k, node v u k ∈ grid v u) ∧
      (∀ B : ℝ, (∀ v ∈ s, ∀ u, ∀ j ∈ grid v u, |(j : ℝ)| ≤ B) →
        ∀ v ∈ s, ∀ u k, |(node v u k : ℝ)| ≤ B) ∧
      ∀ test : Place → (V → ℤ) → Prop,
        (∀ v ∈ s, ∀ x, (∀ u, x u ∈ grid v u) → test v x) →
        ∀ v ∈ s, ∀ k : V → Fin L, test v (fun u => node v u (k u)) := by
  classical
  have hex : ∀ v u, ∃ f : Fin L → ℤ,
      v ∈ s → Function.Injective f ∧ ∀ k, f k ∈ grid v u := by
    intro v u
    by_cases hv : v ∈ s
    · let e := (Fintype.equivFin (↥(grid v u))).symm
      have h : L ≤ Fintype.card (↥(grid v u)) := by simpa using hcard v hv u
      let idx : Fin L → Fin (Fintype.card (↥(grid v u))) :=
        fun i => ⟨i.val, lt_of_lt_of_le i.isLt h⟩
      refine ⟨fun k => (e (idx k)).val, fun _ => ⟨?_, fun k => (e (idx k)).property⟩⟩
      intro i j hij
      have he : idx i = idx j := e.injective (Subtype.ext hij)
      have hval := congrArg (fun k : Fin (Fintype.card (↥(grid v u))) => k.val) he
      exact Fin.ext hval
    · exact ⟨fun _ => 0, fun h => (hv h).elim⟩
  choose node hn using hex
  refine ⟨node, fun v hv u => (hn v u hv).1, fun v hv u => (hn v u hv).2,
    fun B hb v hv u k => hb v hv u _ ((hn v u hv).2 k), ?_⟩
  exact fun test ht v hv k => ht v hv _ fun u => (hn v u hv).2 (k u)

end Q484.Tensor
