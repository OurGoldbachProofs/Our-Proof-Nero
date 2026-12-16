import Q484.Quant.DiscHeightChain

namespace Q484.Quant
open Q484.Tensor MvPolynomial

private theorem disc_eval_cast {F K V : Type} [Field F] [Field K] (σ : F →+* K)
    (x : V → F) (p : MvPolynomial V F) :
    σ (eval x p) = eval (σ ∘ x) (MvPolynomial.map σ p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf => simp only [map_mul, map_X, eval_X, hf, Function.comp_apply]

/-- The equality at the selected completion determines every tensor
entry over the number field. The finite-place coefficient maps are
only applied to individual polynomial matrices. -/
theorem disc_grid_descent {F K I J V : Type} [Field F] [Field K]
    [Fintype I] [DecidableEq I] {t : ℕ} (σ : F →+* K)
    (L : List (Matrix I I (MvPolynomial V F))) (E : Matrix I J (MvPolynomial V F))
    (x : V → F) (T : (Fin t → I) × (Fin t → J) → F)
    (layers : List (Matrix I I (MvPolynomial V K)))
    (terminal : Matrix I J (MvPolynomial V K)) (nodes : V → K)
    (hL : layers = L.map (fun A => A.map (MvPolynomial.map σ)))
    (hE : terminal = E.map (MvPolynomial.map σ)) (hx : nodes = σ ∘ x)
    (he : ∀ j, σ (T j) =
      pathTensor ((layers.prod * terminal).map (eval nodes)) j.1 j.2) :
    ∀ j, T j = pathTensor ((L.prod * E).map (eval x)) j.1 j.2 := by
  have hprod : layers.prod * terminal = (L.prod * E).map (MvPolynomial.map σ) := by
    rw [hL, hE, pathValuesMap]
  intro j
  apply σ.injective
  rw [he, hprod, hx]
  simp only [pathTensor, Matrix.of_apply, map_prod, Matrix.map_apply, disc_eval_cast]

end Q484.Quant
