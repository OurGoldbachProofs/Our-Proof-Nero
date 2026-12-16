import Q473Plus.Lie.TraceReduction
import Q473Plus.Effect.Specialize

namespace Q473Plus.Lie.Primes
open Q473.Rank Q473Plus.Effect.Swap

/-- The trace tensor over a coefficient ring in which the integral
Gram determinant is invertible. -/
def integralTensor {N R : Type} [CommRing R] {r : ℕ}
    (e : Fin r → Matrix N N ℤ) (B : Matrix (Fin r) (Fin r) R) :
    Matrix (N × N) (N × N) R :=
  Matrix.of fun ij ab => ∑ t, (e t ij.1 ab.1 : R) *
    (∑ k, B t k * (e k ij.2 ab.2 : R))

theorem traceModel_of_split_gram
    {N J R K L σ : Type} [Fintype N] [DecidableEq N] [Fintype J] [DecidableEq J]
    [CommRing R] [Field K] [Field L] [Fintype σ]
    {p D r : ℕ} [CharP L p]
    (A : σ → Matrix N N ℤ) (g : ℕ)
    (embed : R →+* K) (inj : Function.Injective embed) (reduce : R →+* L)
    (e : Fin r → Matrix N N ℤ) (M : Matrix (Fin r) (Fin r) ℤ)
    (hM : M.det ≠ 0) (hd : M.det.natAbs ≤ D) (hp : D < p)
    (B : Matrix (Fin r) (Fin r) R) (hB : B * (Int.castRingHom R).mapMatrix M = 1)
    (P : Matrix (J × J) (N × N) K) (Q : Matrix (N × N) (J × J) K)
    (inv : Q * P = 1) (C : Coordinates J)
    (change : P * embed.mapMatrix (integralTensor e B) = splitSwap C * P)
    (mult : ∀ x, 2 ≤ C.mult (C.block x) ∧ C.mult (C.block x) ≤ 2*g ∧
      (C.mult (C.block x) : K) ≠ 0)
    (E : Subalgebra L (Matrix N N L))
    (he : ∀ t, (Int.castRingHom L).mapMatrix (e t) ∈ E)
    (hspan : ∀ a ∈ E, ∃ c : Fin r → L, a = ∑ t, c t • (Int.castRingHom L).mapMatrix (e t))
    (hg : ∀ i j, M i j = (e i * e j).trace)
    (hmem : ∀ y : σ → L, linComb A y ∈ E) : TraceModel A g L := by
  have hz := transport_zero _ _ P Q inv change (2*g) (splitSwap_identity C (2*g) mult)
  have hu := gram_det_unit (K := L) M hM hd hp
  have hmap : reduce.mapMatrix ((Int.castRingHom R).mapMatrix M) =
      (Int.castRingHom L).mapMatrix M := by
    ext i j
    change reduce (M i j : R) = (M i j : L)
    rw [map_intCast]
  have hinv : reduce.mapMatrix B = ((Int.castRingHom L).mapMatrix M)⁻¹ := by
    have h := congrArg reduce.mapMatrix hB
    rw [map_mul, hmap, map_one] at h
    calc
      _ = reduce.mapMatrix B * (((Int.castRingHom L).mapMatrix M) *
          ((Int.castRingHom L).mapMatrix M)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, h, Matrix.one_mul]
  refine traceModel_of_integral_gram A g E _ he hspan M hM hd hp ?_
    (reduce.mapMatrix (integralTensor e B)) ?_ (reduce_identity embed inj reduce _ _ hz) hmem
  · intro i j
    rw [hg, ← map_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Int.cast_sum]
    rfl
  · intro i j a b
    rw [← hinv]
    change reduce (∑ t, (e t i a : R) * (∑ k, B t k * (e k j b : R))) = _
    simp only [map_sum, map_mul, map_intCast, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rfl

end Q473Plus.Lie.Primes
