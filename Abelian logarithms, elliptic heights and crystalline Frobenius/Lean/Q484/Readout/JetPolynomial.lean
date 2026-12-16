import Q484.Readout.JetDet

namespace Q484.Readout
open MvPolynomial Matrix
noncomputable section

def jetPolynomial (ι : Type) [DecidableEq ι] :
    Matrix (Unit ⊕ ι ⊕ (ι × ι)) (Unit ⊕ ι ⊕ (ι × ι)) (MvPolynomial ι ℚ) :=
  Matrix.of fun x y =>
    let e := (Pi.single y 1 : (Unit ⊕ ι ⊕ (ι × ι)) → ℚ)
    match x with
    | .inr (.inl i) => C (e (.inr (.inl i))) + C (e (.inl ())) * (-X i)
    | j => C (e j)

theorem jetPolynomial_map {ι : Type} [DecidableEq ι] [Fintype ι]
    {K : Type*} [Field K] [CharZero K] (z : ι → K) :
    (jetPolynomial ι).map (aeval z) = jetMatrix z := by
  ext x y
  rw [Matrix.map_apply, jetMatrix, LinearMap.toMatrix'_apply]
  rcases x with (_ | i | ij)
  · change _ = (Pi.single y 1 : (Unit ⊕ ι ⊕ (ι × ι)) → K) (.inl ())
    simp only [jetPolynomial, Matrix.of_apply, Pi.single_apply]
    split_ifs <;> simp
  · change _ = (Pi.single y 1 : (Unit ⊕ ι ⊕ (ι × ι)) → K) (.inr (.inl i)) +
      (Pi.single y 1 : (Unit ⊕ ι ⊕ (ι × ι)) → K) (.inl ()) * (-z i)
    simp only [jetPolynomial, Matrix.of_apply, Pi.single_apply, map_add, map_mul, map_neg, aeval_X]
    split_ifs <;> simp
  · change _ = (Pi.single y 1 : (Unit ⊕ ι ⊕ (ι × ι)) → K) (.inr (.inr ij))
    simp only [jetPolynomial, Matrix.of_apply, Pi.single_apply]
    split_ifs <;> simp

theorem jetPolynomial_det (ι : Type) [DecidableEq ι] [Fintype ι] :
    (jetPolynomial ι).det = 1 := by
  apply MvPolynomial.funext
  intro z
  rw [map_one]
  have h : ∀ p : MvPolynomial ι ℚ, eval z p = aeval z p := by
    intro p
    simp [aeval_eq_eval]
  rw [h, AlgHom.map_det]
  change ((jetPolynomial ι).map (aeval z)).det = 1
  rw [jetPolynomial_map, jetMatrix_det]

end
end Q484.Readout

