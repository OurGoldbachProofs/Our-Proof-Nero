import Q484.Crystal.TraceTransportBasisLaurent

namespace Q484.Crystal
open Polynomial
variable {R B T : Type*} [CommRing R] [CommRing B] [CommRing T]
    [Algebra R B] [Algebra R T] [Algebra B T] [IsScalarTower R B T]

theorem trace_laurent_gap_fraction (x y : B) (z : T) (hz : algebraMap B T y * z = 1)
    (e : B ≃ₗ[R] (Fin 3 → R[X])) (E : T ≃ₗ[R] (Fin 3 → ℤ →₀ R))
    (sq : ∀ s, e (algebraMap R B s * x^2) = fun i => if i = 2 then C s else 0)
    (frac : ∀ (t : T) (n : ℕ) (a : B), t * algebraMap B T y ^ n = algebraMap B T a →
      ∀ i j, E t i j = traceLaurentLeft (e a) i (j+n)) (s : R) :
    E (s • (-(algebraMap B T x ^ 2 * z))) = -traceLaurentGap s := by
  rw [smul_neg,map_neg]
  apply congrArg Neg.neg
  have hd : (s • (algebraMap B T x ^ 2 * z)) * algebraMap B T y ^ 1 =
      algebraMap B T (algebraMap R B s * x^2) := by
    rw [pow_one,smul_mul_assoc,mul_assoc,mul_comm z,hz,mul_one,map_mul,map_pow,
      ← IsScalarTower.algebraMap_apply,Algebra.smul_def]
  funext i
  ext j
  rw [frac _ 1 _ hd,sq,trace_laurent_left]
  by_cases hi : i = 2
  · subst i
    simp only [if_true,traceLaurentGap,Polynomial.coeff_C,Finsupp.single_apply,Nat.cast_one]
    split_ifs <;> first | rfl | omega
  · simp [hi,traceLaurentGap]

end Q484.Crystal
