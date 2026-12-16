import Q484.Curve.AugmentedIsogeny
import Q484.Curve.TranslateEtale
import Q484.Geometry.EtaleFromDual

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Spread Q484.Local
open scoped CategoryTheory.MonObj
noncomputable section
variable {K : Type} [Field K] [IsAlgClosed K]

set_option backward.isDefEq.respectTransparency false in
theorem augmented_etale_evaluation (C B Q : AbelianVariety K)
    (π : C.variety ⟶ B.variety) [IsMonHom π]
    (r : C.variety ⟶ Q.variety) [IsMonHom r]
    {d : ℕ} (D : B.parameters (Fin d)) (hd : B.goodParameters D)
    (h : Function.Bijective (chartDerivative
      (D.pull π (MonObj.one_comp (X := fieldSource K) π))))
    (P : B.points) (y : Q.points) (z : C.points) (m : ℕ) (hm : 0 < m)
    (hp : mapPoints C B π z = m • P) (hy : mapPoints C Q r z = m • y) :
    ∃ (f : B.variety ⟶ Q.variety) (_ : IsMonHom f) (n : ℕ), 0 < n ∧
      mapPoints B Q f P = n • y := by
  have : Etale π.left := (chart_dual_lift C B π D hd h).etale
  exact augmented_evaluation C B Q π r P y z m hm hp hy

#print axioms augmented_etale_evaluation
end
end Q484.Curve
