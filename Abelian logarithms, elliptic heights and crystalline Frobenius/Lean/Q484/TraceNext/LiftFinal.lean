import Q484.TraceNext.LiftError

namespace Q484.TraceNext
open Q484.Compression

/-- Transfer one localized shift from the active register to the original
basis, retaining its rank fraction and charging the entrywise error once. -/
theorem liftFinal (T Y : Type) [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
    {X I W : Type} [Fintype X] [Fintype I] [Fintype W] (g : I ≃ W)
    (U : Matrix X (T × Y × I) ℂ) (V : Matrix (T × Y × I) X ℂ)
    (Z : Matrix X X ℂ) (Z₀ A L E : Matrix W W ℂ) {cap ε z' κ : ℝ}
    (hcard : Fintype.card (T × Y × I) = Fintype.card X)
    (hX : (Fintype.card X : ℝ) ≤ cap)
    (hU : ∀ i j, ‖U i j‖ ≤ cap) (hV : ∀ i j, ‖V i j‖ ≤ cap)
    (hε : 0 ≤ ε) (hsmall : cap^4 * ε ≤ z'/2)
    (hZ : Z = U * registerShift T (registerShift Y (Z₀.submatrix g g)) * V)
    (hsplit : Z₀ - A = L + E) (hr : (L.rank : ℝ) ≤ κ * Fintype.card W)
    (hE : ∀ i j, ‖E i j‖ ≤ ε) :
    ∃ L₀ E₀ : Matrix X X ℂ,
      Z - U * registerShift T (registerShift Y (A.submatrix g g)) * V = L₀ + E₀ ∧
      (L₀.rank : ℝ) ≤ κ * Fintype.card X ∧ ∀ i j, ‖E₀ i j‖ ≤ z'/2 := by
  obtain ⟨L₀, E₀, heq, hL₀, hE₀⟩ :=
    liftErrorSplit T Y g U V Z₀ A L E hε hU hV hsplit hE
  rw [hZ]
  refine ⟨L₀, E₀, heq, ?_, ?_⟩
  · refine (Nat.cast_le.mpr hL₀).trans ?_
    rw [Nat.cast_mul, Nat.cast_mul]
    calc
      _ ≤ (Fintype.card T : ℝ) * (Fintype.card Y * (κ * Fintype.card W)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (by positivity)) (by positivity)
      _ = κ * Fintype.card X := by
        rw [← hcard, Fintype.card_prod, Fintype.card_prod, Fintype.card_congr g,
          Nat.cast_mul, Nat.cast_mul]
        ring
  · intro i j
    have hc : 0 ≤ cap := (Nat.cast_nonneg _).trans hX
    refine (hE₀ i j).trans (le_trans ?_ hsmall)
    rw [hcard]
    refine mul_le_mul_of_nonneg_right ?_ hε
    calc
      _ ≤ cap^2 * cap * cap := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hX 2) hc) hc
      _ = cap^4 := by ring

end Q484.TraceNext
