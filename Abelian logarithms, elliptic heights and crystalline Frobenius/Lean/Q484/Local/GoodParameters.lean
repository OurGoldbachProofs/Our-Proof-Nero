import Q484.Local.SectionTangent
import Q484.Local.DerivationSpan

open AlgebraicGeometry CategoryTheory Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Local
attribute [local instance] chartAlgebra

theorem parameterIdeal_of_lie {K : Type*} [NormedField K] {ρ : Type*} [Fintype ρ]
    {A : Over (Spec (.of K))} [GrpObj A] {e : fieldSource K ⟶ A}
    (C : RegularChart A e ρ) (hC : IsAffineOpen C.U)
    (hinj : Function.Injective (fun v : lieSpace A e => fun i => Lie.eval A e v (C.germ i))) :
    RingHom.ker (chartEvaluation C e C.he).toRingHom ≤
      Ideal.span (Set.range (parameterDiff (chartEvaluation C e C.he) C.coord)) ⊔
        (RingHom.ker (chartEvaluation C e C.he).toRingHom) ^ 2 := by
  apply parameterIdeal_of_additive
  intro D hD hL hzero f
  obtain ⟨v, hv⟩ := sectionTangent C hC D hD hL
  have h : v = 0 := by
    apply hinj
    funext i
    change Lie.eval A e v (C.germ i) = Lie.eval A e 0 (C.germ i)
    rw [map_zero]
    exact (hv (C.coord i)).trans (hzero i)
  rw [← hv, h, map_zero]
  rfl

end Q484.Local
