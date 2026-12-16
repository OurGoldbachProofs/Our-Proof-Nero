import Q473Plus.Effect.Transport
import Q473Plus.Effect.MatrixUnits

namespace Q473Plus.Effect.Swap

/-- Work over an order localised away from the Gram discriminant. Its
    characteristic-zero embedding and residue homomorphism need not have
    the same codomain. The split coordinates are used only upstairs. -/
theorem reduced_fixed_zero {I N R K L : Type*}
    [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N]
    [CommRing R] [Field K] [Field L]
    (embed : R →+* K) (inj : Function.Injective embed) (reduce : R →+* L)
    (S : Matrix (I × I) (I × I) R)
    (P : Matrix (N × N) (I × I) K) (Q : Matrix (I × I) (N × N) K)
    (inv : Q * P = 1) (C : Coordinates N)
    (change : P * embed.mapMatrix S = splitSwap C * P)
    (g : ℕ) (mult : ∀ x, 2 ≤ C.mult (C.block x) ∧ C.mult (C.block x) ≤ 2*g ∧
      (C.mult (C.block x) : K) ≠ 0)
    (good : ∀ m : ℕ, 2 ≤ m → m ≤ 2*g → (m : L)^2 ≠ 1)
    (w : I × I → L) (hw : (reduce.mapMatrix S).mulVec w = w) :
    w = 0 := by
  have hz := transport_zero _ _ P Q inv change (2*g) (splitSwap_identity C (2*g) mult)
  exact fixed_zero _ g (reduce_identity embed inj reduce S (2*g) hz) good w hw

end Q473Plus.Effect.Swap
