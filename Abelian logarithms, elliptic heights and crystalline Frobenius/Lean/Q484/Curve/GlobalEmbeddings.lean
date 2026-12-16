import Q484.Curve.PointTrace
import Q484.Curve.LocalOrbit

namespace Q484.Curve
open Polynomial Module
noncomputable section
open scoped Classical

abbrev TraceSplittingField := (descentQuintic ℚ).SplittingField

instance traceSplittingGalois : IsGalois ℚ TraceSplittingField :=
  { to_isSeparable := by infer_instance, to_normal := Normal.of_isSplittingField (descentQuintic ℚ) }

private def rootEmbeddings (E : Type) [Field E] [CharZero E] :
    (DescentField →ₐ[ℚ] E) ≃ (descentQuintic ℚ).rootSet E where
  toFun f := ⟨f descentTheta, by
    rw [mem_rootSet]
    refine ⟨(descentQuinticMonic _).ne_zero, ?_⟩
    have h : (f descentTheta)^5 = (f descentTheta)^3 + 1 := by
      simpa using congrArg f descentThetaRelation
    simp [descentQuintic, h]⟩
  invFun z := AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ E) z.val (mem_rootSet.mp z.property).2
  left_inv f := by
    apply AlgHom.toRingHom_injective
    apply AdjoinRoot.ringHom_ext
    · exact Subsingleton.elim _ _
    · simp [descentTheta]; rfl
  right_inv z := by
    apply Subtype.ext
    apply AdjoinRoot.lift_root
    exact (mem_rootSet.mp z.property).2

def traceEnumeration (E : Type) [Field E] [CharZero E]
    (hs : ((descentQuintic ℚ).map (algebraMap ℚ E)).Splits) :
    Fin 5 ≃ (DescentField →ₐ[ℚ] E) :=
  (Fintype.equivFinOfCardEq ((Polynomial.card_rootSet_eq_natDegree
    descentQuinticRat.separable hs).trans (descentQuinticDegree ℚ))).symm.trans
      (rootEmbeddings E).symm

def globalTraceEnumeration := traceEnumeration TraceSplittingField
  (Polynomial.SplittingField.splits _)

variable [DecidableEq DescentField]

def globalPointTrace : (descentCurve DescentField).Point →+ (descentCurve ℚ).Point :=
  pointTrace ℚ (fun i => (globalTraceEnumeration i).toRingHom)
    (pointTrace_stable ℚ globalTraceEnumeration)

theorem globalPointTrace_degree (P : (descentCurve ℚ).Point) :
    globalPointTrace (descentPointMap (algebraMap ℚ DescentField) P) = 5 • P := by
  apply pointTrace_degree
  intro i
  exact Subsingleton.elim _ _

theorem globalPointTrace_sum {E : Type*} [Field E] [CharZero E] [DecidableEq E]
    [IsAlgClosed E] (e : Fin 5 ≃ (DescentField →ₐ[ℚ] E))
    (P : (descentCurve DescentField).Point) :
    descentPointMap (algebraMap ℚ E) (globalPointTrace P) =
      ∑ i, descentPointMap (e i).toRingHom P := by
  let ext : TraceSplittingField →ₐ[ℚ] E := IsAlgClosed.lift
  let g (i : Fin 5) := ext.comp (globalTraceEnumeration i)
  have hg : Function.Injective g := by
    intro i j h
    apply globalTraceEnumeration.injective
    apply AlgHom.ext
    intro z
    exact ext.injective (DFunLike.congr_fun h z)
  let perm := Equiv.ofBijective (e.symm ∘ g)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨e.symm.injective.comp hg, rfl⟩)
  have hg' (i : Fin 5) : ext.toRingHom.comp (globalTraceEnumeration i).toRingHom =
      (e (perm i)).toRingHom := congrArg AlgHom.toRingHom (e.apply_symm_apply (g i)).symm
  rw [show algebraMap ℚ E = ext.toRingHom.comp (algebraMap ℚ TraceSplittingField)
    from Subsingleton.elim _ _, ← descentPointMap_comp]
  unfold globalPointTrace
  rw [pointTrace_sum, map_sum]
  simp only [descentPointMap_comp, hg']
  exact Equiv.sum_comp perm (fun i => descentPointMap (e i).toRingHom P)

end
end Q484.Curve




