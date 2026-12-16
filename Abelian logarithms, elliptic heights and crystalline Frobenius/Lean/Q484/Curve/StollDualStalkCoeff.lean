import Q484.Curve.StollDualGenericCoeff
import Q484.Curve.StollDualSpecialize
import Q484.Curve.StollDualRange
import Q484.Curve.StollDualPair
namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local
attribute [local instance] Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
variable {k : Type} [Field k] (X : Over (Spec (.of k))) [IsIntegral X.left]
    (x : fieldSource k ⟶ X)
local notation "F" => X.left.functionField
local notation "R" => stollStalk X x
local notation "eta" => X.left.fromSpecStalk (genericPoint X.left)

theorem stollDualStalkCoeff [Algebra k F]
    (D : Derivation k R R) (E : Derivation k F F)
    (hDE : ∀ r, algebraMap R F (D r) = E (algebraMap R F r))
    (Z : Scheme.{0}) (π₁ π₂ : Z ⟶ X.left) (Δ : X.left ⟶ Z)
    (hpb : IsPullback π₁ π₂ X.hom X.hom) (d₁ : Δ ≫ π₁ = 𝟙 _) (d₂ : Δ ≫ π₂ = 𝟙 _)
    {Y : Scheme.{0}} (diff : Z ⟶ Y) (U : X.left.Opens) [Nonempty U]
    (V : Y.Opens) (W : Z.Opens) (hp : W ≤ π₁ ⁻¹ᵁ U) (hq : W ≤ π₂ ⁻¹ᵁ U)
    (hD : W ≤ diff ⁻¹ᵁ V) (hΔ : U ≤ Δ ⁻¹ᵁ W)
    (t : Γ(X.left,U)) (r : Γ(Z,W)) (b : Γ(Y,V))
    (factor : diff.appLE V W hD b =
      (π₁.appLE U W hp t - π₂.appLE U W hq t) * r)
    (hconst : ⊤ ≤ (Δ ≫ diff) ⁻¹ᵁ V) :
    ∃ u : R, algebraMap R F u =
      E (X.left.germToFunctionField U t) * X.left.germToFunctionField U (Δ.appLE W U hΔ r) := by
  obtain ⟨v,h₁,h₂,h₀⟩ := stollDualPair X x D Z π₁ π₂ Δ hpb d₁ d₂
  let f := stollDualMap (algebraMap R F)
  let m := Spec.map (CommRingCat.ofHom f)
  let q := m ≫ v
  have e₁ : q ≫ π₁ = Spec.map (CommRingCat.ofHom (stollDualLift E)) ≫ eta := by
    unfold q
    rw [Category.assoc,h₁]
    exact stoll_dual_specialize X x D E hDE
  have e₂ : q ≫ π₂ = Spec.map (CommRingCat.ofHom (stollDualLift (0 : Derivation k F F))) ≫ eta := by
    unfold q
    rw [Category.assoc,h₂]
    exact stoll_dual_specialize X x (0 : Derivation k R R) (0 : Derivation k F F) (fun r => by simp)
  have hv : ⊤ ≤ (v ≫ diff) ⁻¹ᵁ V := by
    apply stollDualRange
    rw [← Category.assoc,h₀,Category.assoc]
    intro y _
    exact hconst (show (X.left.fromSpecStalk (pointSupport X x)) y ∈ (⊤ : X.left.Opens) from trivial)
  have hm : ⊤ ≤ (m ≫ v ≫ diff) ⁻¹ᵁ V := fun y _ =>
    hv (show m y ∈ (⊤ : (Spec (.of (DualNumber R))).Opens) from trivial)
  have hq' : ⊤ ≤ (q ≫ diff) ⁻¹ᵁ V := by unfold q; rwa [Category.assoc]
  refine ⟨(stollDualEval V (v ≫ diff) hv b).snd,?_⟩
  have mapEq := (stollDualEval_map V (v ≫ diff) hv f hm b).trans
    (stollDualEval_transport V (Category.assoc m v diff).symm hm hq' b)
  exact (congrArg (fun z : DualNumber F => z.snd) mapEq).trans
    (stollDualGenericCoeff X E Z π₁ π₂ Δ hpb d₁ d₂ q e₁ e₂ diff U V W hp hq hD hΔ t r b factor hq')

end Q484.Curve
