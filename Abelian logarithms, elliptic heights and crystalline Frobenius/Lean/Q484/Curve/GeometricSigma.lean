import Q484.Curve.CMRank
import Q484.Curve.KernelEmbedding

namespace Q484.Curve
open Q484.Rank Module
noncomputable section

variable {F K V : Type*} [Field F] [CharZero F] [DecidableEq F]
  [Field K] [CharZero K] [AddCommGroup V] [Module K V]

theorem geometric_trace_sigma (Γ : AddSubgroup (geometricTrace (descentCurve F).Point))
    (i : F) (hi : i^2 = -1) (c : F ≃+* F) (hc : c i = -i)
    (p : Equiv.Perm (Fin 5))
    (fixed : ∀ x ∈ Γ, ∀ j, ellipticConj c (x.val (p j)) = x.val j)
    (L : (descentCurve F).Point →+ V) (a : K)
    (scalar : ∀ x, L (ellipticCM i hi x) = a • L x)
    (hr : finrank ℚ (Submodule.span ℚ (rationalTensor _ '' (Γ : Set (geometricTrace (descentCurve F).Point)))) = 2)
    (cover : ∀ x ∈ logPreimage Γ (traceLog L) K,
      ∃ n : ℕ, 0 < n ∧ ∃ y ∈ Γ, ∃ z ∈ Γ, n • x = y + traceAction (ellipticCM i hi) 1 z) :
    finrank ℚ (Submodule.span ℚ (rationalTensor _ '' logPreimage Γ (traceLog L) K)) = 4 := by
  have hf : ∀ x ∈ Γ, traceAction (ellipticConj c) p x = x := by
    intro x hx
    exact Subtype.ext (funext (fixed x hx))
  refine trace_sigma_rank Γ (traceAction (ellipticCM i hi) 1) (traceAction (ellipticConj c) p)
    hf ?_ ?_ (traceLog L) a ?_ hr cover
  · intro x hx
    rw [trace_CM_reverse _ _ p (ellipticCM_reverse i hi c hc),hf x hx]
  · exact fun x _ => trace_CM_square _ (ellipticCM_square i hi) x
  · intro x _
    funext j
    exact scalar (x.val j.succ)

end
end Q484.Curve


