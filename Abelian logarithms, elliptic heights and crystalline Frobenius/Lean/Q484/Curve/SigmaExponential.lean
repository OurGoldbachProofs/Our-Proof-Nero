import Q484.Curve.SigmaExponentialLift
import Q484.Curve.SigmaBasisDifferential

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank Module
open scoped CategoryTheory.MonObj Matrix
set_option maxHeartbeats 1100000

variable {F : Type} [Field F] [CharZero F] [Algebra F ℂ] {d : ℕ}
    (A : AbelianVariety F) (basis : Basis (Fin d) F (lieSpace A.variety A.origin))

structure SigmaExponential where
  b : Basis (Fin (2*d)) ℝ (Fin d → ℂ)
  exp : (Fin d → ℂ) →+ A.pointsOver ℂ
  surj : Function.Surjective exp
  lattice : exp.ker = AddSubgroup.closure (Set.range b)
  natural : ∀ (g : A.variety ⟶ A.variety) [IsMonHom g] (v : Fin d → ℂ),
    exp ((LinearMap.toMatrix basis basis (factorDifferential A A g)).map
      (algebraMap F ℂ) *ᵥ v) = (fieldEnd A ℂ g).val (exp v)

variable {A basis}

theorem SigmaExponential.stable (E : SigmaExponential A basis)
    (g : A.variety ⟶ A.variety) [IsMonHom g] (i : Fin (2*d)) :
    (LinearMap.toMatrix basis basis (factorDifferential A A g)).map
      (algebraMap F ℂ) *ᵥ E.b i ∈ AddSubgroup.closure (Set.range E.b) := by
  have hi : E.b i ∈ E.exp.ker := by
    rw [E.lattice]
    exact AddSubgroup.subset_closure ⟨i,rfl⟩
  rw [← E.lattice,AddMonoidHom.mem_ker,E.natural,AddMonoidHom.mem_ker.mp hi,map_zero]

def SigmaExponential.full (E : SigmaExponential A basis) : Prop :=
  ∀ (h : A.pointsOver ℂ →+ A.pointsOver ℂ),
    (∃ f : Module.End ℂ (Fin d → ℂ), ∀ x, h (E.exp x) = E.exp (f x)) →
    ∃ (g : A.variety ⟶ A.variety) (_ : IsMonHom g), (fieldEnd A ℂ g).val = h

end Q484.Curve
