import Mathlib

namespace Q484.Crystal

theorem trace_local_valuation {L U : Type*} [Field L] [Field U] [Algebra L U]
    (R : Subalgebra L U) (m : Ideal R) [m.IsPrime] (V : ValuationSubring U)
    [Algebra R V] [IsScalarTower R V U] [IsLocalization.AtPrime V m] (w : U) :
    (∃ d : R, d ∉ m ∧ (d : U)*w ∈ R) ∨
      (∃ d : R, d ∉ m ∧ (d : U)*w⁻¹ ∈ R) := by
  have clear_den (z : U) (hz : z ∈ V) : ∃ d : R, d ∉ m ∧ (d : U)*z ∈ R := by
    obtain ⟨⟨a,d⟩,h⟩ := IsLocalization.surj m.primeCompl (⟨z,hz⟩ : V)
    change (⟨z,hz⟩ : V) * algebraMap R V d.val = algebraMap R V a at h
    have he := congrArg (algebraMap V U) h
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at he
    change z * (d.val : U) = (a : U) at he
    refine ⟨d.val,d.property,?_⟩
    rw [mul_comm, he]
    exact a.property
  exact (V.mem_or_inv_mem w).imp (clear_den w) (clear_den w⁻¹)

end Q484.Crystal
