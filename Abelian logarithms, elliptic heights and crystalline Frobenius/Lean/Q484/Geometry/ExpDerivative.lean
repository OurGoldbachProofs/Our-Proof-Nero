import Q484.Geometry.CoordinateMatrix
import Q484.Geometry.DirectionalDual
import Q484.Geometry.ExpGerm

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.VectorExtension
noncomputable section
attribute [local instance] ambientTopology

variable {K L : Type} [Field K] [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {d b : ℕ}
    (C : E.parameters (Fin d)) (good : E.goodParameters C)
    (B : E.parameters (Fin b))

theorem exp_derivative [CompleteSpace L] (exp : (Fin d → L) → E.ambientPoints L)
    (he : ContinuousAt exp 0) (h0 : exp 0 = 0)
    (hder : HasFDerivAt (E.ambientCoord C ∘ exp) (ContinuousLinearMap.id L (Fin d → L)) 0)
    (han : ∀ n : ℕ, ∀ D : E.parameters (Fin n), AnalyticAt L (E.ambientCoord D ∘ exp) 0) :
    HasFDerivAt (E.ambientCoord B ∘ exp) (LinearMap.toContinuousLinearMap
      (Matrix.toLin' ((E.coordinateMatrix C good B).map (algebraMap K L)))) 0 := by
  choose f hrep hd using E.expGerm_represent exp he h0 han
  have hz := fun a => E.expGerm_zero exp he h0 a (f a) (hrep a)
  have hmatch {n : ℕ} (D : E.parameters (Fin n)) (i : Fin n) :
      f (D.germ i) =ᶠ[𝓝 0] (fun v => E.ambientCoord D (exp v) i) :=
    Germ.coe_eq.mp ((hrep _).trans (E.expGerm_section exp he h0 D i))
  have hpar : HasFDerivAt (fun z i => f (C.germ i) z)
      (ContinuousLinearMap.id L (Fin d → L)) 0 := by
    apply hder.congr_of_eventuallyEq
    filter_upwards [Filter.eventually_all.mpr (hmatch C)] with z hz'
    exact funext hz'
  refine E.hasFDerivAt_coordinateMatrix C good B _ (han b B).differentiableAt ?_
  intro v
  funext i
  have h := E.germDirection C good (E.expGerm exp he h0) f hrep hz hd hpar
    (E.expGerm_constants exp he h0) v (B.germ i)
  rw [(hmatch B i).fderiv_eq] at h
  let q := (ContinuousLinearMap.proj i : (Fin b → L) →L[L] L)
  have heq := (q.hasFDerivAt.comp 0 (han b B).differentiableAt.hasFDerivAt).fderiv
  change fderiv L (q ∘ (E.ambientCoord B ∘ exp)) 0 _ = _ at h
  rw [heq] at h
  exact h

end
end Q484.Geometry.VectorExtension

