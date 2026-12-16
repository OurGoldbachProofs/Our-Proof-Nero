import Mathlib

namespace Q484.Criterion
open NumberField MvPolynomial

theorem swapFactors {F I D Ξ V W : Type} [Field F] [NumberField F]
    [Fintype I] [Fintype D] [DecidableEq I] [DecidableEq D]
    (raw : Ξ → Matrix (D × I) (D × I) (MvPolynomial V F))
    (U : Matrix (I × D) (I × D) F) (n B t c : ℕ)
    (b : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ) (X Y : ℝ)
    (K : W → Type) [∀ w, NormedField (K w)] (σ : ∀ w, F →+* K w) (R : ℝ)
    (hr : (1 - U).rank * n ≤ 2 * c * Fintype.card (I × D))
    (hU : ∀ w i j, ‖σ w (U i j)‖ ≤ R)
    (hfin : ∀ (w : FinitePlace F) u i j (d : V →₀ ℕ),
      w (((((raw u).submatrix Prod.swap Prod.swap).map (fun p => p.coeff d)) * U : Matrix (I × D) (I × D) F) i j) ≤
        max (w ((2 : F) ^ B))⁻¹ ((2 : ℝ) ^ b w * (w ((t.factorial : F) ^ c))⁻¹))
    (hinf : ∀ (w : InfinitePlace F) u i j (d : V →₀ ℕ),
      ‖w.embedding (((((raw u).submatrix Prod.swap Prod.swap).map (fun p => p.coeff d)) * U : Matrix (I × D) (I × D) F) i j)‖ ≤
        (2 : ℝ) ^ a w + c * (X * ((2 : ℝ) ^ a w * Y + 1))) :
    let corr := U.submatrix Prod.swap Prod.swap
    (1 - corr).rank * n ≤ 2 * c * Fintype.card (D × I) ∧
    (∀ w i j, ‖σ w (corr i j)‖ ≤ R) ∧
    (∀ (w : FinitePlace F) u i j (d : V →₀ ℕ),
      w ((((raw u).map (fun p => p.coeff d)) * corr : Matrix (D × I) (D × I) F) i j) ≤
        max (w ((2 : F) ^ B))⁻¹ ((2 : ℝ) ^ b w * (w ((t.factorial : F) ^ c))⁻¹)) ∧
    (∀ (w : InfinitePlace F) u i j (d : V →₀ ℕ),
      ‖w.embedding ((((raw u).map (fun p => p.coeff d)) * corr : Matrix (D × I) (D × I) F) i j)‖ ≤
        (2 : ℝ) ^ a w + c * (X * ((2 : ℝ) ^ a w * Y + 1))) := by
  intro corr
  have hm (u : Ξ) (d : V →₀ ℕ) (i j : D × I) :
      ((raw u).map (fun p => p.coeff d) * corr) i j =
        (((raw u).submatrix Prod.swap Prod.swap).map (fun p => p.coeff d) * U)
          i.swap j.swap := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp (Equiv.prodComm I D)
      (fun k => (raw u i k).coeff d * corr k j)).symm
  refine ⟨?_, fun w i j => hU w i.swap j.swap, ?_, ?_⟩
  · have h : 1 - corr = (1 - U).submatrix Prod.swap Prod.swap := by
      ext i j
      have he : i.swap = j.swap ↔ i = j := (Equiv.prodComm D I).injective.eq_iff
      simp [corr, Matrix.one_apply, he]
    rw [h, Fintype.card_congr (Equiv.prodComm D I)]
    exact (Nat.mul_le_mul_right n (Matrix.rank_submatrix_le _ _ _)).trans hr
  · intro w u i j d
    rw [hm]
    exact hfin w u _ _ d
  · intro w u i j d
    rw [hm]
    exact hinf w u _ _ d

end Q484.Criterion
