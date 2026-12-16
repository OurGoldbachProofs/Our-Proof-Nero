import Q484.Crystal.TraceIdempotentGroup

namespace Q484.Crystal
open IsLocalRing
noncomputable section

variable (B : Type*) [CommRing B] [IsLocalRing B]
    {R : Type*} [CommRing R] [Algebra B R] (e : R)

def traceBranchReduction :
    (R ⧸ Ideal.span ({1-e} : Set R)) ⧸
        (maximalIdeal B).map (algebraMap B (R ⧸ Ideal.span ({1-e} : Set R))) ≃+*
      (R ⧸ (maximalIdeal B).map (algebraMap B R)) ⧸
        Ideal.span ({1-traceClosedMap B R e} : Set (R ⧸ (maximalIdeal B).map (algebraMap B R))) := by
  let I := Ideal.span ({1-e} : Set R)
  let J := (maximalIdeal B).map (algebraMap B R)
  have h : (maximalIdeal B).map (algebraMap B (R ⧸ I)) =
      J.map (Ideal.Quotient.mk I) := by
    unfold J
    rw [Ideal.map_map] <;> rfl
  have g : I.map (Ideal.Quotient.mk J) =
      Ideal.span ({1-traceClosedMap B R e} : Set (R ⧸ J)) := by
    unfold I
    rw [Ideal.map_span,Set.image_singleton,map_sub,map_one] <;> rfl
  exact ((Ideal.quotEquivOfEq h).trans (DoubleQuot.quotQuotEquivComm I J)).trans
    (Ideal.quotEquivOfEq g)

theorem trace_branch_reduction_mk (x : R) :
    traceBranchReduction B e (traceClosedMap B (R ⧸ Ideal.span ({1-e} : Set R))
      (Ideal.Quotient.mk (Ideal.span ({1-e} : Set R)) x)) =
    Ideal.Quotient.mk (Ideal.span ({1-traceClosedMap B R e} :
      Set (R ⧸ (maximalIdeal B).map (algebraMap B R)))) (traceClosedMap B R x) := rfl

theorem trace_branch_reduction_symm_mk (x : R) :
    (traceBranchReduction B e).symm
      (Ideal.Quotient.mk (Ideal.span ({1-traceClosedMap B R e} :
        Set (R ⧸ (maximalIdeal B).map (algebraMap B R)))) (traceClosedMap B R x)) =
    traceClosedMap B (R ⧸ Ideal.span ({1-e} : Set R))
      (Ideal.Quotient.mk (Ideal.span ({1-e} : Set R)) x) :=
  (traceBranchReduction B e).symm_apply_eq.mpr (trace_branch_reduction_mk B e x).symm

end
end Q484.Crystal

