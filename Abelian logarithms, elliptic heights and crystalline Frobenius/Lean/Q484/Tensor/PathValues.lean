import Q484.Tensor.Path

namespace Q484.Tensor

variable {F K I J V : Type*} [Fintype I] [DecidableEq I]

theorem pathValuesMap {R S : Type*} [CommSemiring R] [CommSemiring S]
    (σ : R →+* S) (L : List (Matrix I I R)) (D : Matrix I J R) :
    (L.prod * D).map σ = (L.map (fun A => A.map σ)).prod * D.map σ := by
  induction L with
  | nil => simp
  | cons A L ih =>
    rw [List.prod_cons, Matrix.mul_assoc, List.map_cons, List.prod_cons,
      Matrix.mul_assoc, ← ih]
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

variable [Field F] [Field K]

theorem pathEvalMap (σ : F →+* K) (z : V → F) (p : MvPolynomial V F) :
    σ (MvPolynomial.eval z p) =
      MvPolynomial.eval (fun u => σ (z u)) (MvPolynomial.map σ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p u hp => simp [hp]

/-- The common tensor entry before embedding. -/
theorem pathValuesA (σ : F →+* K) (W : List (Matrix I I F)) (E : Matrix I J F)
    {t : ℕ} (ij : (Fin t → I) × (Fin t → J)) :
    σ (pathTensor (W.prod * E) ij.1 ij.2) =
      pathTensor ((W.map (fun A => A.map σ)).prod * E.map σ) ij.1 ij.2 := by
  rw [← pathValuesMap]
  simp only [pathTensor, Matrix.of_apply, Matrix.map_apply, map_prod]

/-- Sampled entries at number-field nodes, before and after embedding. -/
theorem pathValuesT (σ : F →+* K) (L : List (Matrix I I (MvPolynomial V F)))
    (D : Matrix I J (MvPolynomial V F)) {m t : ℕ} (nodes : V → Fin m → F)
    (a : V → Fin m) (ij : (Fin t → I) × (Fin t → J)) :
    σ (pathTensor ((L.prod * D).map (MvPolynomial.eval (fun u => nodes u (a u))))
      ij.1 ij.2) =
      pathTensor (((L.map (fun A => A.map (MvPolynomial.map σ))).prod *
        D.map (MvPolynomial.map σ)).map
          (MvPolynomial.eval (fun u => σ (nodes u (a u))))) ij.1 ij.2 := by
  rw [← pathValuesMap]
  simp only [pathTensor, Matrix.of_apply, Matrix.map_apply, map_prod]
  exact Finset.prod_congr rfl fun r _ => pathEvalMap σ (fun u => nodes u (a u)) _

end Q484.Tensor
