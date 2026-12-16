import Q484.Arch.ExponentialCoordinate
import Q484.Geometry.InverseCoordinates
import Q484.Geometry.AmbientLog
import Q484.Local.AnalyticPi

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical

namespace Q484.Arch
open Q484.Geometry Q484.Readout Q484.TangentBase Q484.Spread
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} {n : ℕ}
set_option maxHeartbeats 2200000

theorem complexExponential.inverse (h : complexExponential E exp)
    (C : E.parameters (Fin n)) (good : E.goodParameters C)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (ht : ∀ x, t x = chartDerivative (baseChart ℂ C) x) :
    let g := fun z => E.ambientCoord C (exp (t.symm z))
    ∃ w : (Fin n → ℂ) → (Fin n → ℂ), AnalyticAt ℂ w 0 ∧ w 0 = 0 ∧
      (∀ᶠ z in 𝓝 0, g (w z) = z) ∧ (∀ᶠ z in 𝓝 0, w (g z) = z) ∧
      ∃ W ∈ 𝓝 (0 : Fin n → ℂ), Set.InjOn (fun z => exp (t.symm z)) W := by
  intro g
  have ha : AnalyticAt ℂ g 0 :=
    Q484.Local.analyticAtFinPi fun i => (h.coordinate C t ht i).1
  have h0 : g 0 = 0 := by
    simp only [g, map_zero]
    let a := restrictPoints E.total (fieldPointArrow K ℂ)
    rw [← map_zero a, E.ambientCoord_extend]
    funext i
    rw [VectorExtension.parameterValues, dite_eq_left C.he]
    exact (congrArg (algebraMap K ℂ) (good.1 i)).trans (map_zero _)
  have hd : fderiv ℂ g 0 = ContinuousLinearMap.id ℂ (Fin n → ℂ) := by
    apply ContinuousLinearMap.ext
    intro v
    funext i
    let q := (ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ)
    have eq : q.comp (fderiv ℂ g 0) = q :=
      (q.hasFDerivAt.comp 0 ha.differentiableAt.hasFDerivAt).unique
        (h.coordinate C t ht i).2
    exact DFunLike.congr_fun eq v
  have hs : HasStrictFDerivAt g (ContinuousLinearMap.id ℂ (Fin n → ℂ)) 0 := by
    rw [← hd]
    exact ha.hasStrictFDerivAt
  obtain ⟨w, _, hw, hr, hl, hw'⟩ := inverse_coordinates h0 hs
  refine ⟨w, hw' ha, hw, hr, hl, {z | w (g z) = z}, hl, ?_⟩
  intro z hz y hy he
  exact Eq.trans (Eq.symm hz) ((congrArg (fun x => w (E.ambientCoord C x)) he).trans hy)

end Q484.Arch
