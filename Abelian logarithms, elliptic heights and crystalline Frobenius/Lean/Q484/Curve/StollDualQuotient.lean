import Q484.Curve.StollDualEval
import Q484.Curve.StollDualRing
import Q484.Curve.CurveDualPull
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

theorem stollDualEval_transport {R : Type} [CommRing R] {X : Scheme.{0}} (U : X.Opens)
    {q q' : Spec (.of (DualNumber R)) ⟶ X} (e : q = q')
    (h : ⊤ ≤ q ⁻¹ᵁ U) (h' : ⊤ ≤ q' ⁻¹ᵁ U) (t : Γ(X,U)) :
    stollDualEval U q h t = stollDualEval U q' h' t := by
  subst q'
  rfl

theorem stollDualQuotient {k F : Type} [Field k] [Field F] [Algebra k F]
    {X Y Z : Scheme.{0}} (U : X.Opens) (V : Y.Opens) (W : Z.Opens)
    (π₁ π₂ : Z ⟶ X) (diff : Z ⟶ Y)
    (hp : W ≤ π₁ ⁻¹ᵁ U) (hq : W ≤ π₂ ⁻¹ᵁ U) (hD : W ≤ diff ⁻¹ᵁ V)
    (t : Γ(X,U)) (r : Γ(Z,W)) (b : Γ(Y,V))
    (factor : diff.appLE V W hD b =
      (π₁.appLE U W hp t - π₂.appLE U W hq t) * r)
    (q : Spec (.of (DualNumber F)) ⟶ Z) (h : ⊤ ≤ q ⁻¹ᵁ W)
    (h' : ⊤ ≤ (q ≫ diff) ⁻¹ᵁ V)
    (D : Derivation k F F) (u : F)
    (e₁ : stollDualEval W q h (π₁.appLE U W hp t) = stollDualLift D u)
    (e₂ : stollDualEval W q h (π₂.appLE U W hq t) = stollDualLift (0 : Derivation k F F) u) :
    (stollDualEval V (q ≫ diff) h' b).snd = D u * (stollDualEval W q h r).fst := by
  rw [← stollDualEval_pull diff V W hD q h h',factor,map_mul,map_sub,e₁,e₂]
  change (u-u) * (stollDualEval W q h r).snd + (D u - 0) * (stollDualEval W q h r).fst = _
  rw [sub_self,zero_mul,zero_add,sub_zero]

end Q484.Curve
