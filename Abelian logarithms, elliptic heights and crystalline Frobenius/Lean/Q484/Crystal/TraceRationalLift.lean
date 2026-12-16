import Q484.Crystal.TraceRationalEquation
import Q484.Crystal.TraceLaurentOrigin
import Q484.Crystal.TraceNoTwoTorsion

namespace Q484.Crystal
open Filter WeierstrassCurve.Affine
variable {L U P : Type*} [Field L] [IsAlgClosed L] [Field U] [Algebra L U] [Infinite P]

theorem trace_rational_lift (W : WeierstrassCurve.Affine L) [W.IsElliptic]
    (F : P → U →ₐ[L] LaurentSeries L) (hreg : ∀ z, ∀ᶠ p in cofinite, 0 ≤ (F p z).order)
    (φ : P → W.Point) (fin : Tendsto φ cofinite cofinite)
    (x y : U) (eval : ∀ᶠ p in cofinite,
      (F p x).coeff 0 = affineCoords W (φ p) false ∧
      (F p y).coeff 0 = affineCoords W (φ p) true) :
    ∃ pull : W.FunctionField →ₐ[L] U, pull (traceGenericX W) = x ∧
      pull (traceGenericY W) = y := by
  have hx : Transcendental L x := by
    intro h
    have hal : Algebra.IsAlgebraic L (IntermediateField.adjoin L {x}) :=
      IntermediateField.isAlgebraic_adjoin_simple h.isIntegral
    have hm : x ∈ IntermediateField.adjoin L {x} :=
      IntermediateField.subset_adjoin L _ (Set.mem_singleton _)
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
      (IntermediateField.adjoin L {x})] at hm
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hm
    obtain ⟨p,hp,hq⟩ := (eval.and (fin.eventually (trace_no_two_torsion W c))).exists
    apply hq.2.1
    rw [← hp.1,(F p).commutes,LaurentSeries.algebraMap_apply,HahnSeries.C_apply]
    simp
  apply trace_generic_embedding W x y hx
  apply trace_rational_equation W F hreg
  filter_upwards [eval,fin.eventually (trace_no_two_torsion W 0)] with p hp hq
  rw [hp.1,hp.2]
  have hn := hq.1
  generalize φ p = Q at hn ⊢
  cases Q with
  | zero => exact (hn rfl).elim
  | some a b h => exact (equation_iff ..).mp h.1

end Q484.Crystal
