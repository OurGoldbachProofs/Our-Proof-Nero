import Q484.Readout.TensorShear

namespace Q484.Readout
open MvPolynomial Matrix
noncomputable section

variable {ι : Type} [DecidableEq ι]

private def shearEntry (x y : Unit ⊕ ι ⊕ (ι × ι)) : MvPolynomial ι ℚ :=
  match x with
  | .inr (.inl i) => C ((Pi.single y 1 : (Unit ⊕ ι ⊕ (ι × ι)) → ℚ) (.inr (.inl i))) +
      C ((Pi.single y 1 : (Unit ⊕ ι ⊕ (ι × ι)) → ℚ) (.inl ())) * X i
  | z => C ((Pi.single y 1 : (Unit ⊕ ι ⊕ (ι × ι)) → ℚ) z)

private theorem shearEntry_degree (x y : Unit ⊕ ι ⊕ (ι × ι)) :
    (shearEntry x y).totalDegree ≤ 1 := by
  rcases x with (_ | i | ij)
  · simp [shearEntry]
  · unfold shearEntry
    apply (totalDegree_add _ _).trans
    refine max_le (by simp) ((totalDegree_mul _ _).trans ?_)
    simp
  · simp [shearEntry]

def tensorShearPolynomial (k : ℕ) (x y : Fin k → Unit ⊕ ι ⊕ (ι × ι)) :
    MvPolynomial ι ℚ := ∏ i, shearEntry (x i) (y i)

theorem tensorShearPolynomial_degree (k : ℕ) (x y : Fin k → Unit ⊕ ι ⊕ (ι × ι)) :
    (tensorShearPolynomial k x y).totalDegree ≤ k := by
  unfold tensorShearPolynomial
  apply (totalDegree_finsetProd _ _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => shearEntry_degree (x i) (y i))

variable [Fintype ι]

private theorem shearEntry_aeval (x y : Unit ⊕ ι ⊕ (ι × ι)) (u : ι → ℂ) :
    aeval u (shearEntry x y) = LinearMap.toMatrix' (coordinateShear u).toLinearMap x y := by
  rw [LinearMap.toMatrix'_apply]
  rcases x with (_ | i | ij)
  · change _ = (Pi.single y 1 : (Unit ⊕ ι ⊕ (ι × ι)) → ℂ) (.inl ())
    simp only [shearEntry, map_add, map_mul, aeval_X, Pi.single_apply]
    split_ifs <;> simp
  · change _ = (Pi.single y 1 : (Unit ⊕ ι ⊕ (ι × ι)) → ℂ) (.inr (.inl i)) + (Pi.single y 1 : (Unit ⊕ ι ⊕ (ι × ι)) → ℂ) (.inl ()) * u i
    simp only [shearEntry, map_add, map_mul, aeval_X, Pi.single_apply]
    split_ifs <;> simp
  · change _ = (Pi.single y 1 : (Unit ⊕ ι ⊕ (ι × ι)) → ℂ) (.inr (.inr ij))
    simp only [shearEntry, map_add, map_mul, aeval_X, Pi.single_apply]
    split_ifs <;> simp

set_option maxHeartbeats 800000 in
theorem tensorShearPolynomial_aeval (k : ℕ) (x y : Fin k → Unit ⊕ ι ⊕ (ι × ι))
    (u : ι → ℂ) :
    aeval u (tensorShearPolynomial k x y) = LinearMap.toMatrix' (tensorShear k u).toLinearMap x y := by
  rw [LinearMap.toMatrix'_apply]
  let A := LinearMap.toMatrix' (coordinateShear u).toLinearMap
  change _ = ∑ z : Fin k → Unit ⊕ ι ⊕ (ι × ι), (∏ i, A (x i) (z i)) * (Pi.single y 1 : (Fin k → Unit ⊕ ι ⊕ (ι × ι)) → ℂ) z
  simp only [tensorShearPolynomial, map_prod, shearEntry_aeval]
  simp [Pi.single_apply, A]

end
end Q484.Readout


