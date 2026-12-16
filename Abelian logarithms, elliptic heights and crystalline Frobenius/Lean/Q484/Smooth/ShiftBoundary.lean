import Q484.Smooth.Cyclic

namespace Q484.Smooth

open Matrix

variable {N : ℕ} [NeZero N] {J : Type*} [Fintype J]

/-- The columns may take arbitrary values outside the retained grid. -/
theorem shiftBoundary_rank (u : ℤ) (f : ℤ → J → ℂ) :
    ((Matrix.of fun (i : Fin N) j => f ((i.val : ℤ) + u) j) -
      cyclicShift N u * (Matrix.of fun (i : Fin N) j => f (i.val : ℤ) j)).rank ≤
        u.natAbs := by
  classical
  let A : Matrix (Fin N) J ℂ :=
    (Matrix.of fun i j => f ((i.val : ℤ) + u) j) -
      cyclicShift N u * (Matrix.of fun (i : Fin N) j => f (i.val : ℤ) j)
  let s : Finset (Fin N) := Finset.univ.filter fun i =>
    (i.val : ℤ) + u < 0 ∨ (N : ℤ) ≤ (i.val : ℤ) + u
  have hs : Fintype.card (↥s) ≤ u.natAbs := by
    let e : ↥s → Fin u.natAbs := fun i =>
      ⟨if u < 0 then i.val.val else N - 1 - i.val.val, by
        have hi := (Finset.mem_filter.mp i.property).2
        have := i.val.isLt
        split <;> omega⟩
    have he : Function.Injective e := by
      intro i j hij
      have h := congrArg Fin.val hij
      apply Subtype.ext
      apply Fin.ext
      have hi := i.val.isLt
      have hj := j.val.isLt
      by_cases hu : u < 0 <;> simp [e, hu] at h <;> omega
    simpa using Fintype.card_le_of_injective e he
  have hzero (i : Fin N) (hi : i ∉ s) (j : J) : A i j = 0 := by
    simp [s] at hi
    have hidx : ((cyclicIndex i u).val : ℤ) = (i.val : ℤ) + u := by
      change ((((i.val : ℤ) + u) % (N : ℤ)).toNat : ℤ) = _
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_of_nonneg (by omega)]
    simp [A, Matrix.mul_apply, cyclicShift, ite_mul, hidx]
  let L : Matrix (Fin N) (↥s) ℂ := Matrix.of fun i k => if i = k.val then 1 else 0
  let R : Matrix (↥s) J ℂ := Matrix.of fun k j => A k.val j
  have hfac : A = L * R := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : i ∈ s
    · rw [Finset.sum_eq_single (⟨i, hi⟩ : ↥s)]
      · simp [L, R]
      · intro k _ hk
        have hn : i ≠ k.val := fun h => hk (Subtype.ext h.symm)
        simp [L, hn]
      · simp
    · rw [hzero i hi j]
      symm
      apply Finset.sum_eq_zero
      intro k _
      have hn : i ≠ k.val := fun h => hi (h.symm ▸ k.property)
      simp [L, hn]
  change A.rank ≤ _
  rw [hfac]
  exact (Matrix.rank_mul_le_left L R).trans (L.rank_le_card_width.trans hs)

end Q484.Smooth
