import Q484.Smooth.ShiftBoundary

namespace Q484.Smooth

open Matrix
noncomputable section

variable {R : Type*} [Fintype R] [DecidableEq R] {N : ℕ} [NeZero N]

def tensorCyclicShift (N : ℕ) [NeZero N] (u : R → ℤ) :
    Matrix (R → Fin N) (R → Fin N) ℂ :=
  Matrix.of fun i j => if (fun r => cyclicIndex (i r) (u r)) = j then 1 else 0

def crossingRows (N : ℕ) (u : R → ℤ) : Finset (R → Fin N) :=
  Finset.univ.filter fun i => ∃ r, (i r).val + u r < 0 ∨ (N : ℤ) ≤ (i r).val + u r

/-- Encode the crossing coordinate and its boundary offset, overwriting
that coordinate with an arbitrary new grid value. -/
lemma crossingRows_card (N : ℕ) (u : R → ℤ) :
    Fintype.card (↥(crossingRows N u)) * N ≤
      Fintype.card (R → Fin N) * ∑ r, (u r).natAbs := by
  classical
  let s := crossingRows N u
  have hex (i : ↥s) : ∃ r, (i.val r).val + u r < 0 ∨
      (N : ℤ) ≤ (i.val r).val + u r := (Finset.mem_filter.mp i.property).2
  choose c hc using hex
  let offset (r : R) (x : Fin N) := if u r < 0 then x.val else N - 1 - x.val
  have hinj (r : R) : Function.Injective (offset r) := by
    intro x y h
    apply Fin.ext
    by_cases hneg : u r < 0 <;> simp [offset, hneg] at h <;> omega
  let enc : ↥s × Fin N → (R → Fin N) × (Σ r : R, Fin (u r).natAbs) :=
    fun p => (Function.update p.1.val (c p.1) p.2,
      ⟨c p.1, ⟨offset (c p.1) (p.1.val (c p.1)), by
        have h := hc p.1
        have := (p.1.val (c p.1)).isLt
        unfold offset
        split <;> omega⟩⟩)
  have he : Function.Injective enc := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have hr : c i = c j := congrArg (fun z => z.2.1) h
    have ho : offset (c i) (i.val (c i)) = offset (c j) (j.val (c j)) :=
      congrArg (fun z => z.2.2.val) h
    have hu : Function.update i.val (c i) a = Function.update j.val (c j) b :=
      congrArg Prod.fst h
    rw [hr] at hu ho
    apply Prod.ext
    · apply Subtype.ext
      funext r
      by_cases hrc : r = c j
      · subst r
        exact hinj (c j) ho
      · simpa [hrc] using congrFun hu r
    · simpa using congrFun hu (c j)
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma, s] using
    Fintype.card_le_of_injective enc he

theorem tensorShiftBoundary_rank {J : Type*} [Fintype J] (u : R → ℤ)
    (f : (R → ℤ) → J → ℂ) :
    ((Matrix.of fun (i : R → Fin N) j => f (fun r => (i r).val + u r) j) -
      tensorCyclicShift N u *
        (Matrix.of fun (i : R → Fin N) j => f (fun r => ((i r).val : ℤ)) j)).rank * N ≤
      Fintype.card (R → Fin N) * ∑ r, (u r).natAbs := by
  classical
  let A : Matrix (R → Fin N) J ℂ :=
    (Matrix.of fun i j => f (fun r => (i r).val + u r) j) -
      tensorCyclicShift N u *
        (Matrix.of fun (i : R → Fin N) j => f (fun r => ((i r).val : ℤ)) j)
  let s := crossingRows N u
  have hzero (i : R → Fin N) (hi : i ∉ s) (j : J) : A i j = 0 := by
    have hidx : (fun r => ((cyclicIndex (i r) (u r)).val : ℤ)) =
        (fun r => (i r).val + u r) := by
      funext r
      have hb : ¬ ((i r).val + u r < 0 ∨ (N : ℤ) ≤ (i r).val + u r) :=
        fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, h⟩)
      change ((((i r).val + u r) % (N : ℤ)).toNat : ℤ) = _
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_of_nonneg (by omega)]
    simp [A, Matrix.mul_apply, tensorCyclicShift, ite_mul, hidx]
  let L : Matrix (R → Fin N) (↥s) ℂ := Matrix.of fun i k => if i = k.val then 1 else 0
  let B : Matrix (↥s) J ℂ := Matrix.of fun k j => A k.val j
  have hfac : A = L * B := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : i ∈ s
    · rw [Finset.sum_eq_single (⟨i, hi⟩ : ↥s)]
      · simp [L, B]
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
  change A.rank * N ≤ _
  rw [hfac]
  exact (Nat.mul_le_mul_right N
    ((Matrix.rank_mul_le_left L B).trans L.rank_le_card_width)).trans (crossingRows_card N u)

end
end Q484.Smooth
