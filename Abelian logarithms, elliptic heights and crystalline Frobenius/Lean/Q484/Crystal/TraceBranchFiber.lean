import Q484.Crystal.TraceBranchKernelIso
import Q484.Crystal.TraceBranchTransport
import Q484.Crystal.TraceBranchReduction

open CategoryTheory AlgebraicGeometry IsLocalRing
namespace Q484.Crystal
universe u
set_option maxHeartbeats 2400000
variable {B R H : Type u} [CommRing B] [IsLocalRing B] [CommRing R] [Algebra B R] [CommRing H]
    (q : H ≃+* R ⧸ (maximalIdeal B).map (algebraMap B R)) (a : R)

noncomputable def traceBranchFiber :
    (H ⧸ Ideal.span ({1 - q.symm (traceClosedMap B R a)} : Set H)) ≃+*
      ((R ⧸ Ideal.span ({1-a} : Set R)) ⧸ (maximalIdeal B).map
        (algebraMap B (R ⧸ Ideal.span ({1-a} : Set R)))) :=
  (traceBranchTransport q (traceClosedMap B R a)).trans (traceBranchReduction B a).symm


theorem trace_branch_fiber_mk (x : R) :
    traceBranchFiber q a (Ideal.Quotient.mk
      (Ideal.span ({1 - q.symm (traceClosedMap B R a)} : Set H))
      (q.symm (traceClosedMap B R x))) =
    traceClosedMap B (R ⧸ Ideal.span ({1-a} : Set R))
      (Ideal.Quotient.mk (Ideal.span ({1-a} : Set R)) x) := by
  unfold traceBranchFiber
  rw [RingEquiv.trans_apply,trace_branch_transport_mk,RingEquiv.apply_symm_apply,
    trace_branch_reduction_symm_mk]

noncomputable def traceSpecEquiv {D T : Type u} [CommRing D] [CommRing T] (e : D ≃+* T) :
    Spec (.of T) ≅ Spec (.of D) where
  hom := Spec.map (CommRingCat.ofHom e.toRingHom)
  inv := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp,← Spec.map_id]
    apply congrArg Spec.map
    ext x
    exact e.apply_symm_apply x
  inv_hom_id := by
    rw [← Spec.map_comp,← Spec.map_id]
    apply congrArg Spec.map
    ext x
    exact e.symm_apply_apply x

theorem trace_branch_fiber_spec :
    (traceSpecEquiv (traceBranchFiber q a)).hom ≫
      traceBranchSpec (q.symm (traceClosedMap B R a)) ≫
      Spec.map (CommRingCat.ofHom (q.symm.toRingHom.comp (traceClosedMap B R))) =
    Spec.map (CommRingCat.ofHom (traceClosedMap B (R ⧸ Ideal.span ({1-a} : Set R)))) ≫
      traceBranchSpec a := by
  unfold traceBranchSpec
  change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp,← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  ext x
  exact trace_branch_fiber_mk q a x

end Q484.Crystal
