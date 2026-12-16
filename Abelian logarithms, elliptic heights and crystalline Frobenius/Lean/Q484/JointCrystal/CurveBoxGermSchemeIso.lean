import Q484.JointCrystal.CurveBoxGermUniversalHom
import Q484.JointCrystal.CurveBoxGermScalar
import Q484.JointCrystal.CurveBoxGermChartMap
import Q484.JointCrystal.CurveBoxGermLimitTransport
import Q484.Geometry.Lift

namespace Q484.JointCrystal
open Q484.Geometry CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2500000

/-- The universal morphism induces the very same parameter comparison after
choosing the source kernel coordinate by the scalar on the vector kernel. -/
theorem curveBoxGermSchemeIso {K : Type} [NontriviallyNormedField K] [CharZero K]
    [DecidableEq K] {W : WeierstrassCurve.Affine K}
    {A : AbelianVariety K} (E F : VectorExtension A) (de : E.degree = 1) (df : F.degree = 1)
    (ue : E.universal) (uf : F.universal)
    (eA : A.points ≃+ W.Point) (c : F.points → K) :
    let π := eA.toAddMonoidHom.comp (E.project (fieldSource K))
    let ρ := eA.toAddMonoidHom.comp (F.project (fieldSource K))
    ∃ (f : E.total ≅ F.total) (j : E.points ≃+ F.points) (s : K),
      IsMonHom f.hom ∧ IsMonHom f.inv ∧ f.hom ≫ F.projection = E.projection ∧
      (∀ x, (j x).toMul = x.toMul ≫ f.hom) ∧ (∀ x, ρ (j x) = π x) ∧ s ≠ 0 ∧
      (∀ t, j (curveBoxGermKernel E de t) = curveBoxGermKernel F df (s*t)) ∧
      let κ := curveBoxGermScaleKernel (curveBoxGermKernel E de) s
      (∀ t, j (κ t) = curveBoxGermKernel F df t) ∧
      (∀ x, curveBoxGermParams ρ (curveBoxGermKernel F df) c (j x) =
        curveBoxGermParams π κ (c ∘ j) x) ∧
      ∀ p x v, ParameterLimit (K := K) p (curveBoxGermParams ρ (curveBoxGermKernel F df) c)
        (j x) v ↔ ParameterLimit (K := K) p (curveBoxGermParams π κ (c ∘ j)) x v := by
  intro π ρ
  obtain ⟨f,j,hf,hg,pf,ej,pj⟩ := curveBoxGermUniversalIso E F ue uf
  obtain ⟨s,hs,scale⟩ := curveBoxGermScalarIso E F de df f j pf ej
  have ep (x : E.points) : ρ (j x) = π x := congrArg eA (pj x)
  let κ := curveBoxGermScaleKernel (curveBoxGermKernel E de) s
  have ek (t : K) : j (κ t) = curveBoxGermKernel F df t := by
    change j (curveBoxGermKernel E de (t/s)) = _
    rw [scale,mul_comm,div_mul_cancel₀ _ hs]
  have ji := curveBoxGermKernel_injective F df
  have ki : Function.Injective κ := by
    intro x y h
    exact ji ((ek x).symm.trans ((congrArg j h).trans (ek y)))
  have ker (x : E.points) : π x = 0 ↔ ∃ t, κ t = x := by
    rw [← ep]
    change eA (F.project (fieldSource K) (j x)) = 0 ↔ _
    rw [map_eq_zero_iff eA eA.injective,curveBoxGermKernel_exact F df]
    exact exists_congr fun t => by rw [← ek,j.injective.eq_iff]
  have ec (x r : E.points) (_ : π (x+r) ≠ 0) : c (j x+j r) = (c ∘ j) (x+r) := by
    rw [Function.comp_apply,map_add]
  refine ⟨f,j,s,hf,hg,pf,ej,ep,hs,scale,ek,?_,?_⟩
  · exact curveBoxGermParamsTransport π κ (c ∘ j) ρ _ c ki ji ker j ep ek ec
  · exact curveBoxGermLimitTransport π κ (c ∘ j) ρ _ c ki ji ker j ep ek ec

end Q484.JointCrystal
