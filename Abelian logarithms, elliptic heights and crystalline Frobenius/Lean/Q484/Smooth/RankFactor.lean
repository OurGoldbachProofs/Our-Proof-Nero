import Q484.Local.RankMinor
import Q484.Local.Factorization

namespace Q484.Smooth

open Matrix

variable {I : Type*} [Fintype I] {B : ℝ} {r : ℕ}

/-- A maximum minor of the transpose gives bounded interpolation
coefficients on the left and original rows on the right. -/
theorem boundedRankFactor (A : Matrix I I ℂ) (hr : A.rank ≤ r)
    (hB : ∀ i j, ‖A i j‖ ≤ B) :
    ∃ (L : Matrix I (Fin r) ℂ) (R : Matrix (Fin r) I ℂ),
      L * R = A ∧ (∀ i k, ‖L i k‖ ≤ 1) ∧ (∀ k j, ‖R k j‖ ≤ B) := by
  classical
  cases isEmpty_or_nonempty I with
  | inl hempty =>
    exact ⟨0, 0, by ext i; exact isEmptyElim i, fun i => isEmptyElim i,
      fun _ j => isEmptyElim j⟩
  | inr hI =>
    obtain ⟨a, b, hd⟩ := Q484.Local.exists_rank_minor A.transpose
    obtain ⟨c, U, hU, hu⟩ := Q484.Local.maximumMinorFactorization A.transpose
      (Fintype.card_fin _).symm a b hd
    let n := A.transpose.rank
    have hn : n ≤ r := by simpa [n, Matrix.rank_transpose] using hr
    have hb : 0 ≤ B := by
      obtain ⟨i⟩ := hI
      exact (norm_nonneg _).trans (hB i i)
    let L : Matrix I (Fin r) ℂ := Matrix.of fun i k =>
      if h : k.val < n then U ⟨k.val, h⟩ i else 0
    let R : Matrix (Fin r) I ℂ := Matrix.of fun k j =>
      if h : k.val < n then A (c ⟨k.val, h⟩) j else 0
    refine ⟨L, R, ?_, ?_, ?_⟩
    · ext i j
      have he := congrArg (fun M : Matrix I I ℂ => M j i) hU
      simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.submatrix_apply,
        id_eq] at he
      rw [Matrix.mul_apply, he]
      let s := Finset.univ.filter (fun k : Fin r => k.val < n)
      calc
        _ = ∑ k ∈ s, L i k * R k j := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro k hk h
          have h' : ¬ k.val < n := fun e => h (Finset.mem_filter.mpr ⟨hk, e⟩)
          simp [L, h']
        _ = _ := by
          symm
          refine Finset.sum_bij (fun k _ => Fin.castLE hn k) ?_ ?_ ?_ ?_
          · intro k _
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩
          · intro k _ l _ h
            exact Fin.ext (congrArg (fun t : Fin r => t.val) h)
          · intro k hk
            exact ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro k _
            simp [L, R, k.isLt, mul_comm]
    · intro i k
      change ‖if h : k.val < n then U ⟨k.val, h⟩ i else 0‖ ≤ 1
      split
      · exact hu _ _
      · simp
    · intro k j
      change ‖if h : k.val < n then A (c ⟨k.val, h⟩) j else 0‖ ≤ B
      split
      · exact hB _ _
      · simpa using hb

theorem rankFactor (A : Matrix I I ℂ) (hr : A.rank ≤ r)
    (hB : ∀ i j, ‖A i j‖ ≤ B) :
    ∃ (L : Matrix I (Fin r) ℂ) (R : Matrix (Fin r) I ℂ),
      L * R = A ∧ (∀ i k, ‖L i k‖ ≤ 1) ∧
        (∀ k j, ‖R k j‖ ≤ (Fintype.card I : ℝ) * B) := by
  obtain ⟨L, R, he, hl, hr'⟩ := boundedRankFactor A hr hB
  refine ⟨L, R, he, hl, fun k j => (hr' k j).trans ?_⟩
  letI : Nonempty I := ⟨j⟩
  exact le_mul_of_one_le_left ((norm_nonneg _).trans (hB j j))
    (by exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := I))))

end Q484.Smooth

