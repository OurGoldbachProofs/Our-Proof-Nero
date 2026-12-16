import Q484.Crystal.TwoChartComparison
import Q484.Crystal.KahlerPrimitive

namespace Q484.Crystal
noncomputable section
open KaehlerDifferential
universe u
variable {R : Type*} [CommRing R] {B C T : Type u}
  [CommRing B] [CommRing C] [CommRing T]
  [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  {L M J : Type*}
  {A E F G : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F] [AddCommGroup G] [Module R G]
  {X : ChartSquare R A E F G}

set_option maxHeartbeats 800000 in
theorem PrimitiveCover.compare_classes
    (P : PrimitiveCover R B C T B C T L M J)
    (p : ChartSquare.Comparison X (kahlerChartSquare R B C T))
    (u : X.H1 →ₗ[R] X.H1) (a : E × F →ₗ[R] E × F)
    (hu : ∀ z : LinearMap.ker X.next, ∃ w : LinearMap.ker X.next,
      w.val = a z.val ∧ u (Submodule.Quotient.mk z) = Submodule.Quotient.mk w)
    (i : L) (j : M)
    (comm : ∀ z : LinearMap.ker X.next, ∃ t,
      (p.b (a z.val).1,p.c (a z.val).2) - P.oneMap i j (p.b z.val.1,p.c z.val.2) =
        kahlerTotalD R B C T t)
    (k : L) (m : M) (x : X.H1) :
    ChartSquare.compare p (u x) = P.classes k m (ChartSquare.compare p x) := by
  rw [P.classes_independent i j k m]
  exact ChartSquare.compare_natural p u (P.classes i j) a (P.oneMap i j) hu
    (fun z => ⟨P.cycles i j z,rfl,rfl⟩) comm x

end
end Q484.Crystal
