import Q484.OnePlaceFull.Joint
import Q484.OnePlaceFull.StationDegree

namespace Q484.CompareFull
open Q484.OnePlaceFull Q484.ExtensionsFull Q484.Tensor Q484.Smooth Q484.Criterion
open scoped Classical

theorem nodeRead {F X V Ξ : Type} [Field F] [Fintype X] [DecidableEq X]
    {n m N ℓ : ℕ} (indices : Finset ℕ) (coeff : Fin (m*ℓ) × Bool → ℕ → F)
    (digits : Fin (m*ℓ) × Bool → ℕ → List Ξ)
    (corr : Fin (m*ℓ) × Bool → Matrix X X F)
    (poly : Ξ → Matrix X X (MvPolynomial V F))
    (out : Matrix (sliceEndpoint n m N ℓ) X F) (input : Matrix X (sliceEndpoint n m N ℓ) F)
    (z : V → F) :
    (sliceMatrix (stationPoly indices coeff digits corr poly) word
      (out.map MvPolynomial.C) (input.map MvPolynomial.C)).map (MvPolynomial.eval z) =
    sliceMatrix ((fun t => ∑ j ∈ indices, coeff t j •
      ((digits t j).map (fun l => (poly l).map (MvPolynomial.eval z))).prod) + corr)
      word out input := by
  have aux {I J : Type} (P : Matrix I J F) :
      (P.map (MvPolynomial.C : F →+* MvPolynomial V F)).map (MvPolynomial.eval z) = P := by
    ext i j : 1
    simp
  have h : (fun t => (stationPoly indices coeff digits corr poly t).map (MvPolynomial.eval z)) =
      (fun t => ∑ j ∈ indices, coeff t j •
        ((digits t j).map (fun l => (poly l).map (MvPolynomial.eval z))).prod) + corr :=
    funext (stationPoly_eval indices coeff digits corr poly z)
  rw [sliceMatrix_map, aux, aux, h]

#print axioms nodeRead
end Q484.CompareFull
