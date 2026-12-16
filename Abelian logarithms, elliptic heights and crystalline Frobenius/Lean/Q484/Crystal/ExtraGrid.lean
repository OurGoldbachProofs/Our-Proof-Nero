import Q484.Height.Grid

namespace Q484.Crystal

open Q484.Height

/- Lines 1859–1878 and 3014–3025. The starting point absorbs the
offset of the consecutive block. Its length may be smaller than N. -/
theorem blockBallUnique {G : Type*} [AddCommGroup G] {N L : ℕ}
    (hL : L ≤ N) (x t d : G) (ht : N • t = 0)
    (ho : ∀ a : ℕ, 0 < a → a < N → a • t ≠ 0)
    (U : AddSubgroup G) (hu : ∀ z ∈ U, N • z = 0 → z = 0)
    {i j : Fin L} (hi : x + i.val • t - d ∈ U)
    (hj : x + j.val • t - d ∈ U) : i = j := by
  have inj := grid_injective (N := L) x t
    (fun a ha hal => ho a ha (lt_of_lt_of_le hal hL))
  have common : ∀ k : Fin L, N • (x + k.val • t) = N • x := by
    intro k
    rw [smul_add, smul_comm N k.val t, ht, smul_zero, add_zero]
  exact grid_ball_unique N _ inj _ common U hu d hi hj

/-- A deletion index records a projection and one of its deleted points.
The two fixed projections each have just the origin as a deleted point.
The exceptional sets are returned with their exact membership rules. -/
theorem extraGridCount {δ G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {N L : ℕ} (hL : L ≤ N) (deleted : Finset δ)
    (x t d : δ → G) (U : δ → AddSubgroup G)
    (ht : ∀ a, N • t a = 0)
    (ho : ∀ a, ∀ b : ℕ, 0 < b → b < N → b • t a ≠ 0)
    (hu : ∀ a, ∀ z ∈ U a, N • z = 0 → z = 0)
    (y s : Fin 2 → H) (V : Fin 2 → AddSubgroup H)
    (hs : ∀ a, N • s a = 0)
    (he : ∀ a, ∀ b : ℕ, 0 < b → b < N → b • s a ≠ 0)
    (hv : ∀ a, ∀ z ∈ V a, N • z = 0 → z = 0) :
    ∃ old extra : Finset (Fin L),
      (∀ i, i ∈ old ↔ ∃ a ∈ deleted, x a + i.val • t a - d a ∈ U a) ∧
      (∀ i, i ∈ extra ↔ ∃ a, y a + i.val • s a ∈ V a) ∧
      old.card ≤ deleted.card ∧ extra.card ≤ 2 ∧
      (old ∪ extra).card ≤ deleted.card + 2 := by
  classical
  let bad (a : δ) := Finset.univ.filter (fun i : Fin L =>
    x a + i.val • t a - d a ∈ U a)
  let fixed (a : Fin 2) := Finset.univ.filter (fun i : Fin L =>
    y a + i.val • s a ∈ V a)
  have orig := grid_exception_count deleted bad (by
    intro a _ i hi j hj
    exact blockBallUnique hL (x a) (t a) (d a) (ht a) (ho a) (U a) (hu a)
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  have added : (Finset.univ.biUnion fixed).card ≤ 2 := by
    have bound := grid_exception_count Finset.univ fixed (by
      intro a _ i hi j hj
      apply blockBallUnique hL (y a) (s a) 0 (hs a) (he a) (V a) (hv a)
      · rw [sub_zero]
        exact (Finset.mem_filter.mp hi).2
      · rw [sub_zero]
        exact (Finset.mem_filter.mp hj).2)
    simpa using bound
  refine ⟨deleted.biUnion bad, Finset.univ.biUnion fixed, ?_, ?_, orig, added,
    (Finset.card_union_le _ _).trans (Nat.add_le_add orig added)⟩
  · simp [bad]
  · simp [fixed]

end Q484.Crystal
