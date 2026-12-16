import Q484.Curve.StollDualGeneric
import Q484.Curve.StollDualGenericPair
import Q484.Curve.StollDualQuotient
namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Q484.Geometry Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
variable {k : Type} [Field k] (X : Over (Spec (.of k))) [IsIntegral X.left]
local notation "F" => X.left.functionField
local notation "eta" => X.left.fromSpecStalk (genericPoint X.left)

theorem stollDualGenericCoeff [Algebra k X.left.functionField]
    (D : Derivation k F F) (Z : Scheme.{0}) (π₁ π₂ : Z ⟶ X.left) (Δ : X.left ⟶ Z)
    (hpb : IsPullback π₁ π₂ X.hom X.hom) (d₁ : Δ ≫ π₁ = 𝟙 _) (d₂ : Δ ≫ π₂ = 𝟙 _)
    (q : Spec (.of (DualNumber F)) ⟶ Z)
    (e₁ : q ≫ π₁ = Spec.map (CommRingCat.ofHom (stollDualLift D)) ≫ eta)
    (e₂ : q ≫ π₂ = Spec.map (CommRingCat.ofHom (stollDualLift (0 : Derivation k F F))) ≫ eta)
    {Y : Scheme.{0}} (diff : Z ⟶ Y) (U : X.left.Opens) [hU : Nonempty U]
    (V : Y.Opens) (W : Z.Opens) (hp : W ≤ π₁ ⁻¹ᵁ U) (hq : W ≤ π₂ ⁻¹ᵁ U)
    (hD : W ≤ diff ⁻¹ᵁ V) (hΔ : U ≤ Δ ⁻¹ᵁ W)
    (t : Γ(X.left,U)) (r : Γ(Z,W)) (b : Γ(Y,V))
    (factor : diff.appLE V W hD b =
      (π₁.appLE U W hp t - π₂.appLE U W hq t) * r)
    (h' : ⊤ ≤ (q ≫ diff) ⁻¹ᵁ V) :
    (stollDualEval V (q ≫ diff) h' b).snd =
      D (X.left.germToFunctionField U t) * X.left.germToFunctionField U (Δ.appLE W U hΔ r) := by
  have hzero := stollDualGenericPair X D Z π₁ π₂ Δ hpb d₁ d₂ q e₁ e₂
  let u : U := Classical.choice hU
  have h := stollDualGenericOpen X Z Δ q hzero U ⟨u.val,u.property⟩ W hΔ
  have h₁ : ⊤ ≤ (q ≫ π₁) ⁻¹ᵁ U := fun y hy => hp (h hy)
  have h₂ : ⊤ ≤ (q ≫ π₂) ⁻¹ᵁ U := fun y hy => hq (h hy)
  obtain ⟨hD₁,v₁⟩ := stollDualGeneric X D U
  obtain ⟨hD₂,v₂⟩ := stollDualGeneric X (0 : Derivation k F F) U
  have ee₁ := (stollDualEval_pull π₁ U W hp q h h₁ t).trans
    ((stollDualEval_transport U e₁ h₁ hD₁ t).trans (v₁ t))
  have ee₂ := (stollDualEval_pull π₂ U W hq q h h₂ t).trans
    ((stollDualEval_transport U e₂ h₂ hD₂ t).trans (v₂ t))
  refine (stollDualQuotient U V W π₁ π₂ diff hp hq hD t r b factor q h h' D _ ee₁ ee₂).trans ?_
  have hx : eta (⊥ : PrimeSpectrum F) ∈ U := stollGenericDomain X U (show
    (⊥ : PrimeSpectrum F) ∈ (⊤ : (Spec (.of F)).Opens) from trivial)
  exact congrArg (fun z => D (X.left.germToFunctionField U t) * z)
    ((curveDualEval_fst W q h (eta ≫ Δ) (hΔ hx) hzero r).trans
      ((sectionValue_pullLE Δ W U hΔ r eta hx).symm.trans
        (stollGenericValue X U (Δ.appLE W U hΔ r))))

end Q484.Curve
