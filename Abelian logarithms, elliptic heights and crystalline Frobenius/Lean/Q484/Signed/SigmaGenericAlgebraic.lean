import Q484.Crystal.TraceAtlas

namespace Q484.Signed
open Q484.Crystal WeierstrassCurve.Affine

variable {K : Type*} [Field K] (E : WeierstrassCurve K)

theorem sigma_genericX_transcendental :
    Transcendental K (traceGenericX E.toAffine) := by
  obtain ⟨f,hx,_,_⟩ := trace_laurent_origin E.toAffine
  exact trace_transcendental f _ hx

theorem sigma_genericX_atlas [DecidableEq K] [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine) :
    Transcendental K (traceGenericX E.toAffine) :=
  trace_transcendental (A.F 0) _ A.ox

set_option maxHeartbeats 1200000 in
theorem sigma_genericY_algebraic [E.IsElliptic] (F : Subfield K)
    [Algebra F E.toAffine.FunctionField]
    (hmap : ∀ a : F, algebraMap F E.toAffine.FunctionField a = algebraMap K E.toAffine.FunctionField a.val)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0)
    (h2 : E.a₂ ∈ F) (h4 : E.a₄ ∈ F) (h6 : E.a₆ ∈ F) :
    IsAlgebraic (IntermediateField.adjoin F {traceGenericX E.toAffine})
      (traceGenericY E.toAffine) := by
  let T := IntermediateField.adjoin F {traceGenericX E.toAffine}
  have hx : traceGenericX E.toAffine ∈ T :=
    IntermediateField.subset_adjoin F _ (Set.mem_singleton _)
  have coeff (a : K) (ha : a ∈ F) : algebraMap K E.toAffine.FunctionField a ∈ T := by
    have he := T.algebraMap_mem (⟨a,ha⟩ : F)
    rw [hmap] at he
    exact he
  have eq := (equation_iff ..).mp (trace_generic_nonsingular E.toAffine).1
  simp only [WeierstrassCurve.map,WeierstrassCurve.toAffine,h1,h3,map_zero,zero_mul,add_zero] at eq
  have hy : traceGenericY E.toAffine ^ 2 ∈ T := by
    rw [eq]
    exact T.add_mem (T.add_mem (T.add_mem (T.pow_mem hx 3)
      (T.mul_mem (coeff _ h2) (T.pow_mem hx 2))) (T.mul_mem (coeff _ h4) hx)) (coeff _ h6)
  apply IsIntegral.isAlgebraic
  apply IsIntegral.of_pow (n := 2) (by decide)
  exact isIntegral_algebraMap (R := T) (A := E.toAffine.FunctionField) (x := ⟨_,hy⟩)

theorem sigma_genericY_subfield [E.IsElliptic] (F : Subfield K)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0)
    (h2 : E.a₂ ∈ F) (h4 : E.a₄ ∈ F) (h6 : E.a₆ ∈ F) :
    letI := Algebra.compHom E.toAffine.FunctionField (algebraMap F K)
    IsAlgebraic (IntermediateField.adjoin F {traceGenericX E.toAffine})
      (traceGenericY E.toAffine) := by
  letI := Algebra.compHom E.toAffine.FunctionField (algebraMap F K)
  exact sigma_genericY_algebraic E F (fun _ => rfl) h1 h3 h2 h4 h6

end Q484.Signed
