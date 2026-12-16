import Mathlib

namespace Q484.Tensor
open NumberField IsDedekindDomain

variable (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    [Algebra ℚ_[p] (v.adicCompletion K)] [ContinuousSMul ℚ_[p] (v.adicCompletion K)]

/-- Density avoids any choice of normalization of the absolute value. -/
theorem completionIntegral_mem (c : ℤ_[p]) :
    algebraMap ℚ_[p] (v.adicCompletion K) (c : ℚ_[p]) ∈ v.adicCompletionIntegers K := by
  have hc : Continuous fun z : ℤ_[p] =>
      algebraMap ℚ_[p] (v.adicCompletion K) (z : ℚ_[p]) := by
    have h : Continuous (fun z : ℤ_[p] => (z : ℚ_[p])) := continuous_subtype_val
    have h1 : Continuous (fun z : ℤ_[p] => (z : ℚ_[p]) • (1 : v.adicCompletion K)) :=
      h.smul continuous_const
    simpa only [Algebra.smul_def, mul_one] using h1
  refine DenseRange.induction_on PadicInt.denseRange_natCast c ?_ ?_
  · exact (Valued.isClosed_valuationSubring (v.adicCompletion K)).preimage hc
  · intro n
    rw [PadicInt.coe_natCast, map_natCast]
    induction n with
    | zero => rw [Nat.cast_zero]; exact zero_mem _
    | succ n ih => rw [Nat.cast_succ]; exact add_mem ih (one_mem _)

noncomputable def completionIntegralMap : ℤ_[p] →+* v.adicCompletionIntegers K where
  toFun c := ⟨_, completionIntegral_mem p v c⟩
  map_one' := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)

@[instance_reducible] noncomputable def completionIntegralAlgebra : Algebra ℤ_[p] (v.adicCompletionIntegers K) :=
  (completionIntegralMap p v).toAlgebra

theorem completionIntegral_smul (c : ℤ_[p]) (x : v.adicCompletionIntegers K) :
    letI := completionIntegralAlgebra p v
    ((c • x : v.adicCompletionIntegers K) : v.adicCompletion K) =
      (c : ℚ_[p]) • (x : v.adicCompletion K) := by
  letI := completionIntegralAlgebra p v
  rw [Algebra.smul_def, Algebra.smul_def]
  rfl

end Q484.Tensor


