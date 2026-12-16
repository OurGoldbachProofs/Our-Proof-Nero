import Q473Plus.Effect.GenericCoordinates
namespace Q473Plus.Effect
open scoped Pointwise
open Matrix
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {a b m n : ℕ} {I J : Type}

def genericMatrices {S : Type} [Field S] [Algebra K S] [DecidableEq S] [Encodable K]
    (L : ℤ × ℤ → Submodule K R)
    (unit : (1 : R) ∈ L (0,0)) (mul : ∀ d e, L d * L e ≤ L (d+e))
    (F : (Fin m → K) →ₗ[K] R)
    (g : R →ₐ[K] S) (inj : Function.Injective (g.toLinearMap.comp F))
    (rangeF : LinearMap.range F = L ((b:ℤ)*a,0))
    (P : Fin n → R) (p : ∀ i, P i ∈ L (b,0))
    (s : R) (hs : s ∈ L (-1,a))
    (H : I → R) (h : ∀ i, H i ∈ L (1,0))
    (T : J → R) (t : ∀ j, T j ∈ L (b,-1)) :
    {A : Matrix (Fin m) (Fin a → Fin n) K // ∀ w, F (A.col w) = ∏ i, P (w i)} ×
    {v : I × J → Fin m → K // ∀ i j, F (v (i,j)) = s * (H i * T j ^ a)} :=
  have bounds := section_ranges L unit mul F rangeF P p s hs H h T t
  (⟨Matrix.of fun i w => (genericCoordinates g F inj _ (bounds.1 w)).val i,
    fun w => (genericCoordinates g F inj _ (bounds.1 w)).property⟩,
    ⟨fun ij => (genericCoordinates g F inj _ (bounds.2 ij.1 ij.2)).val,
    fun i j => (genericCoordinates g F inj _ (bounds.2 i j)).property⟩)
end Q473Plus.Effect
