import Mathlib

namespace Q484.Geometry
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {ι κ : Type*}

/-- An additive map with polynomial coordinates along every line through zero
is homogeneous, since its values on the natural multiples determine each polynomial. -/
theorem kernel_polynomial (d : (ι → K) →+ (κ → K))
    (hp : ∀ v i, ∃ P : Polynomial K, ∀ c : K, P.eval c = d (c • v) i)
    (c : K) (v : ι → K) : d (c • v) = c • d v := by
  funext i
  obtain ⟨P, hP⟩ := hp v i
  have h : P = X * C (d v i) := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinj : Function.Injective (fun n : ℕ => (n : K)) := Nat.cast_injective
    apply (Set.infinite_range_of_injective hinj).mono
    rintro _ ⟨n, rfl⟩
    change P.eval (n : K) = (X * C (d v i)).eval (n : K)
    rw [hP, Nat.cast_smul_eq_nsmul, map_nsmul, Pi.smul_apply, nsmul_eq_mul,
      eval_mul, eval_X, eval_C]
  rw [← hP, h, eval_mul, eval_X, eval_C]
  rfl

end Q484.Geometry
