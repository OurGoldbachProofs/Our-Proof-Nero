import Q484.Signed.SigmaScaleField
import Q484.Signed.SigmaGenericAlgebraic
import Q484.Signed.SigmaPullInvariant

namespace Q484.Signed
open Q484.Crystal Filter PowerSeries WeierstrassCurve.Affine

set_option maxHeartbeats 4000000 in
theorem sigma_pull_algebraic {K : Type*} [NormedField K] [CharZero K] [IsAlgClosed K]
    [DecidableEq K] [IsUltrametricDist K]
    {E E' : WeierstrassCurve K} [E.IsElliptic] [E'.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] [DecidableEq E'.toAffine.FunctionField]
    (f : E.toAffine.Point →+ E'.toAffine.Point) [Finite f.ker]
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)
    {v w : PowerSeries K} (d : SigmaFormalChart E v) (d' : SigmaFormalChart E' w)
    (A : TraceAtlas E.toAffine) (x y : E.toAffine.FunctionField)
    (ev : ∀ᶠ P in cofinite, (A.F P x).coeff 0 = affineCoords E'.toAffine (f P) false ∧
      (A.F P y).coeff 0 = affineCoords E'.toAffine (f P) true)
    (F : Subfield K) [IsAlgClosed F]
    (h2 : E.a₂ ∈ F) (h4 : E.a₄ ∈ F) (h6 : E.a₆ ∈ F) :
    letI := Algebra.compHom E.toAffine.FunctionField (algebraMap F K)
    let H := IntermediateField.adjoin F ({traceGenericX E.toAffine, traceGenericY E.toAffine} :
      Set E.toAffine.FunctionField)
    x ∈ H → y ∈ H → ∃ l : Kˣ, (l : K) ∈ F ∧ sigmaInvariantForm K x y =
      (l : K) • sigmaInvariantForm K (traceGenericX E.toAffine) (traceGenericY E.toAffine) := by
  letI := Algebra.compHom E.toAffine.FunctionField (algebraMap F K)
  letI : CharZero E.toAffine.FunctionField :=
    charZero_of_injective_algebraMap (algebraMap K E.toAffine.FunctionField).injective
  intro H ex ey
  obtain ⟨l,hw⟩ := sigma_pull_invariant f h1 h3 h1' h3' d d' A x y ev
  obtain ⟨ox,oy,eq,_⟩ := sigmaCanonical_spec h1 h3 d
  rw [equation_iff] at eq
  obtain ⟨δ,_,dx,dy⟩ := sigma_kahler_generator E (sigmaCanonical h1 h3 d 0)
    _ _ h1 h3 ox oy eq (sigma_function_field_gen E.toAffine)
  have nb : traceGenericY E.toAffine ≠ 0 := by
    intro h
    rw [h,map_zero,HahnSeries.order_zero] at oy
    omega
  have coeff (a : K) (ha : a ∈ F) : algebraMap K E.toAffine.FunctionField a ∈ H :=
    H.algebraMap_mem (⟨a,ha⟩ : F)
  have ha : traceGenericX E.toAffine ∈ H := IntermediateField.subset_adjoin F _ (by simp)
  have two : (2 : E.toAffine.FunctionField) ∈ H := by simpa using H.add_mem H.one_mem H.one_mem
  have three : (3 : E.toAffine.FunctionField) ∈ H := by
    convert H.add_mem two H.one_mem using 1
    norm_num
  refine ⟨l, sigma_scale_field F (fun _ => rfl) _ _ x y δ (l : K) (sigma_genericX_transcendental E)
    (sigma_genericY_subfield E F h1 h3 h2 h4 h6) nb dx ?_ ex ey hw,hw⟩
  rw [dy]
  exact H.add_mem (H.add_mem (H.mul_mem three (H.pow_mem ha 2))
    (H.mul_mem (H.mul_mem two (coeff _ h2)) ha)) (coeff _ h4)

end Q484.Signed
