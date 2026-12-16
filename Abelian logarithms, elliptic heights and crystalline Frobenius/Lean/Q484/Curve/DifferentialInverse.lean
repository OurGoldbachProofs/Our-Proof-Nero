import Q484.Curve.AugmentedEtale
import Q484.Curve.PositivePoints
import Q484.Curve.JacobianHigh
import Q484.Geometry.ChartExistence

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Spread Q484.Local
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {F : Type} [Field F] [IsAlgClosed F]

theorem differential_etale (X Y : AbelianVariety F)
    (u : X.variety ⟶ Y.variety) [IsMonHom u]
    (bij : Function.Bijective (factorDifferential Y X u)) : Etale u.left := by
  obtain ⟨d,D,hd⟩ := Y.exists_goodParameters
  have he : chartDerivative (D.pull u (MonObj.one_comp (X := fieldSource F) u)) =
      (chartDerivative D).comp (factorDifferential Y X u) := by
    apply LinearMap.ext
    intro v
    obtain ⟨w,hw,h⟩ := mono_push X Y u D v
    have ht : tangentPoint (factorDifferential Y X u v) = tangentPoint v ≫ u.left :=
      (TraceTangent.projected_exists Y.variety X.variety Y.origin X.origin u
        (MonObj.one_comp (X := fieldSource F) u) v).choose_spec
    have hw' : w = factorDifferential Y X u v :=
      tangentPoint_injective (hw.trans ht.symm)
    exact h.symm.trans (congrArg (chartDerivative D) hw')
  have h : Function.Bijective (chartDerivative (D.pull u (MonObj.one_comp (X := fieldSource F) u))) := by
    rw [he]
    exact (lieParameterEquiv Y D hd).bijective.comp bij
  exact (chart_dual_lift X Y u D hd h).etale

theorem differential_inverse (X Y : AbelianVariety F)
    (u : X.variety ⟶ Y.variety) [IsMonHom u]
    (bij : Function.Bijective (factorDifferential Y X u)) :
    ∃ (s : Y.variety ⟶ X.variety) (_ : IsMonHom s) (t : ℕ),
      0 < t ∧ s ≫ u = Y.multiplication (t : ℤ) := by
  have : Etale u.left := differential_etale X Y u bij
  obtain ⟨hf,ho⟩ := augmented_isogeny X Y u
  obtain ⟨t,s,b,ht,hs,_,hb,h⟩ := quotient_isogeny_inverse X Y u
  refine ⟨s,hs,t,ht,positive_points_ext Y _ _ ?_⟩
  intro y
  rw [← Category.assoc,Y.multiplication_apply,natCast_zsmul]
  have e := h y
  rw [← hb y] at e
  exact congrArg Additive.toMul e

end Q484.Curve
