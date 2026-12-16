import Mathlib

namespace Q484.Local

/-- L876–880. Factor the off-box correction through the exceptional columns. -/
theorem offBox_rank {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    (A : Matrix I J K) (s : Finset J)
    (hs : ∀ j ∉ s, ∀ i, A i j = 0) :
    A.rank ≤ s.card := by
  classical
  let U : Matrix I ↥s K := Matrix.of fun i k => A i k.val
  let V : Matrix ↥s J K := Matrix.of fun k j => if k.val = j then 1 else 0
  have he : A = U * V := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hj : j ∈ s
    · rw [Finset.sum_eq_single (⟨j, hj⟩ : ↥s)]
      · simp [U, V]
      · intro k _ hk
        have h : k.val ≠ j := fun e => hk (Subtype.ext e)
        simp [V, h]
      · simp
    · rw [hs j hj i]
      symm
      apply Finset.sum_eq_zero
      intro k _
      have h : k.val ≠ j := fun e => hj (e ▸ k.property)
      simp [V, h]
  rw [he]
  exact (Matrix.rank_mul_le_left U V).trans (by
    simpa using U.rank_le_card_width)

/-- A half-open interval [a,b) loses at most L sites at each end.
The inequality is expressed without division, so it includes L = 0. -/
theorem interval_face_fraction (a b L R : ℕ) (h : L * R ^ 40 ≤ b - a)
    (s : Finset ℕ)
    (hs : ∀ j ∈ s, a ≤ j ∧ j < b ∧ (j < a + L ∨ b ≤ j + L)) :
    s.card ≤ 2 * L ∧ s.card * R ^ 40 ≤ 2 * (b - a) := by
  have sub : s ⊆ Finset.Ico a (a + L) ∪ Finset.Ico (b - L) b := by
    intro j hj
    obtain ⟨ha, hb, he⟩ := hs j hj
    simp only [Finset.mem_union, Finset.mem_Ico]
    omega
  have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Nat.card_Ico, Nat.card_Ico] at bound
  have hc : s.card ≤ 2 * L := by omega
  refine ⟨hc, (Nat.mul_le_mul_right (R ^ 40) hc).trans ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left 2 h

end Q484.Local
