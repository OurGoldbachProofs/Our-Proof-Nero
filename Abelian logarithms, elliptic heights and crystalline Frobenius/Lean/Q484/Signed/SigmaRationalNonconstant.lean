import Q484.Crystal.TraceGermPullback
import Q484.Crystal.TraceNoTwoTorsion

namespace Q484.Signed
open Q484.Crystal Filter

variable {K : Type*} [Field K] [DecidableEq K] [IsAlgClosed K]
    {E E' : WeierstrassCurve K} [E.IsElliptic] [E'.IsElliptic]
    [Infinite E.toAffine.Point] [DecidableEq E.toAffine.FunctionField]
    (f : E.toAffine.Point →+ E'.toAffine.Point) [Finite f.ker]
    (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)
    (A : TraceAtlas E.toAffine) (x y : E.toAffine.FunctionField)
    (ev : ∀ᶠ P in cofinite, (A.F P x).coeff 0 = affineCoords E'.toAffine (f P) false ∧
      (A.F P y).coeff 0 = affineCoords E'.toAffine (f P) true)

include h1' h3' ev

theorem sigma_rational_nonconstant :
    (∀ c : K, x ≠ algebraMap K E.toAffine.FunctionField c) ∧ y ≠ 0 := by
  constructor
  · intro c hx
    obtain ⟨P,hp,hq⟩ := (ev.and
      ((trace_kernel_cofinite f).eventually (trace_no_two_torsion E'.toAffine c))).exists
    apply hq.2.1
    rw [← hp.1,hx,(A.F P).commutes,LaurentSeries.algebraMap_apply,HahnSeries.C_apply]
    simp
  · intro hy
    obtain ⟨P,hp,hq⟩ := (ev.and
      ((trace_kernel_cofinite f).eventually (trace_no_two_torsion E'.toAffine 0))).exists
    apply hq.2.2
    rw [← hp.2,hy,map_zero,HahnSeries.coeff_zero]
    simp [show E'.toAffine.a₁ = 0 from h1',show E'.toAffine.a₃ = 0 from h3']

theorem sigma_rational_transcendental : Transcendental K x ∧ y ≠ 0 := by
  obtain ⟨hx,hy⟩ := sigma_rational_nonconstant f h1' h3' A x y ev
  refine ⟨?_,hy⟩
  intro h
  have hal : Algebra.IsAlgebraic K (IntermediateField.adjoin K {x}) :=
    IntermediateField.isAlgebraic_adjoin_simple h.isIntegral
  have hm : x ∈ IntermediateField.adjoin K {x} :=
    IntermediateField.subset_adjoin K _ (Set.mem_singleton _)
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (IntermediateField.adjoin K {x})] at hm
  obtain ⟨c,hc⟩ := IntermediateField.mem_bot.mp hm
  exact hx c hc.symm

end Q484.Signed
