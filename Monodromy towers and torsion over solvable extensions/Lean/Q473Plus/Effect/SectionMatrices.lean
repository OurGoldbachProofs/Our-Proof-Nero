import Q473Plus.Effect.SectionDegrees
namespace Q473Plus.Effect
open scoped Pointwise
open Matrix
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {a b m n : ℕ} {I J : Type}

def sectionMatrices [DecidableEq R] [Encodable K]
    (L : ℤ × ℤ → Submodule K R)
    (unit : (1 : R) ∈ L (0,0)) (mul : ∀ d e, L d * L e ≤ L (d+e))
    (F : (Fin m → K) →ₗ[K] R)
    (rangeF : LinearMap.range F = L ((b:ℤ)*a,0))
    (P : Fin n → R) (p : ∀ i, P i ∈ L (b,0))
    (s : R) (hs : s ∈ L (-1,a))
    (H : I → R) (h : ∀ i, H i ∈ L (1,0))
    (T : J → R) (t : ∀ j, T j ∈ L (b,-1)) :
    {A : Matrix (Fin m) (Fin a → Fin n) K // ∀ w, F (A.col w) = ∏ i, P (w i)} ×
    {v : I × J → Fin m → K // ∀ i j, F (v (i,j)) = s * (H i * T j ^ a)} :=
  have bounds := section_ranges L unit mul F rangeF P p s hs H h T t
  (multiplicationTable F P bounds.1,productVectors F s H T bounds.2)
end Q473Plus.Effect
