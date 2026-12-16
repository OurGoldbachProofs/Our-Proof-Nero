import Q484.Curve.SigmaExponential
import Q484.Curve.SigmaPeriodUnique

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank Module
open scoped CategoryTheory.MonObj Matrix
set_option maxHeartbeats 1100000

theorem SigmaExponential.realize {F : Type} [Field F] [CharZero F] [Algebra F ℂ] {d : ℕ}
    {A : AbelianVariety F} {basis : Basis (Fin d) F (lieSpace A.variety A.origin)}
    (E : SigmaExponential A basis) (full : E.full) (f : Module.End ℂ (Fin d → ℂ))
    (pres : ∀ x ∈ AddSubgroup.closure (Set.range E.b), f x ∈ AddSubgroup.closure (Set.range E.b)) :
    ∃ (g : A.variety ⟶ A.variety) (_ : IsMonHom g), ∀ v : Fin d → ℂ,
      f v = (LinearMap.toMatrix basis basis (factorDifferential A A g)).map
        (algebraMap F ℂ) *ᵥ v := by
  rw [← E.lattice] at pres
  obtain ⟨h,hh⟩ := sigmaExponentialLift E.exp E.surj f.toAddMonoidHom pres
  obtain ⟨g,hg,eq⟩ := full h ⟨f,hh⟩
  let t := Matrix.toLin' ((LinearMap.toMatrix basis basis (factorDifferential A A g)).map
    (algebraMap F ℂ))
  have ht : f = t := by
    apply sigmaPeriodUnique E.b f t
    intro x
    rw [← E.lattice,AddMonoidHom.mem_ker,map_sub,sub_eq_zero]
    exact (hh x).symm.trans ((congrArg (fun u : AddMonoid.End (A.pointsOver ℂ) =>
      u (E.exp x)) eq.symm).trans (E.natural g x).symm)
  exact ⟨g,hg,fun x => DFunLike.congr_fun ht x⟩

end Q484.Curve
