import Q484.Upper.PolyWordDegree
import Q484.Upper.PolyWordEval

namespace Q484.OnePlaceFull
open MvPolynomial Q484.Upper

variable {A Ξ X V F : Type} [Field F] [Fintype X] [DecidableEq X]
    (indices : Finset ℕ) (coeff : A → ℕ → F) (digits : A → ℕ → List Ξ)
    (corr : A → Matrix X X F) (poly : Ξ → Matrix X X (MvPolynomial V F))

noncomputable def stationPoly (t : A) : Matrix X X (MvPolynomial V F) :=
  (∑ j ∈ indices, (C (coeff t j) : MvPolynomial V F) • ((digits t j).map poly).prod) +
    (corr t).map C

theorem stationPoly_degree {d L : ℕ}
    (hdeg : ∀ l x y, (poly l x y).totalDegree ≤ d)
    (hlen : ∀ t j, j ∈ indices → (digits t j).length ≤ L) (t : A) (x y : X) :
    (stationPoly indices coeff digits corr poly t x y).totalDegree ≤ L*d := by
  simp only [stationPoly, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.map_apply]
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (polyWordDegree poly (digits t j) hdeg x y).trans (Nat.mul_le_mul_right d (hlen t j hj))

theorem stationPoly_eval (z : V → F) (t : A) :
    (stationPoly indices coeff digits corr poly t).map (eval z) =
      (∑ j ∈ indices, coeff t j • ((digits t j).map (fun l => (poly l).map (eval z))).prod) +
        corr t := by
  ext x y
  simp only [stationPoly, Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, map_add, map_sum, map_mul, eval_C]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← polyWordMap, Matrix.map_apply]

theorem stationPoly_eval_map {K : Type} [Field K] (τ : F →+* K) (z : V → K) (t : A) :
    ((stationPoly indices coeff digits corr poly t).map (MvPolynomial.map τ)).map (eval z) =
      (∑ j ∈ indices, τ (coeff t j) • ((digits t j).map
        (fun l => ((poly l).map (MvPolynomial.map τ)).map (eval z))).prod) +
        (corr t).map τ := by
  ext x y
  simp only [stationPoly, Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, map_add, map_sum, map_mul, MvPolynomial.map_C, eval_C]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← polyWordMap, ← polyWordMap, Matrix.map_apply, Matrix.map_apply]

#print axioms stationPoly_degree
#print axioms stationPoly_eval
#print axioms stationPoly_eval_map
end Q484.OnePlaceFull
