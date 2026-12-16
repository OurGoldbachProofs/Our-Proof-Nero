import Mathlib

namespace Q484.Mixed

open Polynomial

/-- Every complex root of unity descends along an embedding of an
algebraically closed field. -/
theorem root_descent {K : Type} [Field K] [IsAlgClosed K] (σ : K →+* ℂ)
    (N : ℕ) (hn : N ≠ 0) (z : ℂˣ) (hz : z ^ N = 1) :
    ∃ x : Kˣ, Units.map σ.toMonoidHom x = z := by
  let : Algebra K ℂ := σ.toAlgebra
  have hpow : (z : ℂ) ^ N = 1 := by
    simpa using congrArg (fun u : ℂˣ => (u : ℂ)) hz
  have hi : IsIntegral K (z : ℂ) := by
    refine ⟨X ^ N - C (1 : K), monic_X_pow_sub_C _ hn, ?_⟩
    simp [hpow]
  let L := IntermediateField.adjoin K ({(z : ℂ)} : Set ℂ)
  let : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hi
  have hm : (z : ℂ) ∈ L := IntermediateField.subset_adjoin K _ (Set.mem_singleton _)
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic L] at hm
  obtain ⟨a, ha⟩ := hm
  change σ a = (z : ℂ) at ha
  have hne : a ≠ 0 := by
    intro h
    exact z.ne_zero (ha.symm.trans (by rw [h, map_zero]))
  refine ⟨Units.mk0 a hne, ?_⟩
  apply Units.ext
  exact ha

end Q484.Mixed
