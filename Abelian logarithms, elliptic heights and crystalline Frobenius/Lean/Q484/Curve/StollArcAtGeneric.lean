import Q484.Curve.StollGenericValueEq
import Q484.Curve.StollPointDerivative
import Q484.Curve.StollArcValue

namespace Q484.Curve
open Filter Topology CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local
open scoped TensorProduct CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {k L : Type} [Field k] [NontriviallyNormedField L] [Algebra k L]

theorem stollArcAtGeneric (X : Over (Spec (.of k))) [IsIntegral X.left]
    (U : X.left.Opens) [Nonempty U] (hU : IsAffineOpen U)
    (x : L → (Over.mk (fieldSpecMap k L) ⟶ X))
    (hx : ∀ z, (x z).left (⊥ : PrimeSpectrum L) ∈ U)
    (z : L) (hc : ∀ a, ContinuousAt (fun w => sectionValue U a (x w).left (hx w)) z)
    (hz : (x z).left (⊥ : PrimeSpectrum L) = genericPoint X.left)
    (t : Γ(X.left,U)) (ht : ∀ᶠ w in 𝓝 z, sectionValue U t (x w).left (hx w) = w)
    (A : AbelianVariety k) {n : ℕ} (chart : A.parameters (Fin n)) (f : X ⟶ A.variety)
    (V : X.left.Opens) [Nonempty V] (s : Γ(X.left,V))
    (hs : X.left.germToFunctionField V s = X.left.germToFunctionField U t)
    (Z : Scheme.{0}) (p q : Z ⟶ X.left) (diff : Z ⟶ A.variety.left)
    (Δ : X.left ⟶ Z) (hpb : IsPullback p q X.hom X.hom)
    (d₁ : Δ ≫ p = 𝟙 _) (d₂ : Δ ≫ q = 𝟙 _)
    (hglobal : ∀ (T : Over (Spec (.of k))) (v w : T ⟶ X) (b : T.left ⟶ Z),
          b ≫ p = v.left → b ≫ q = w.left →
          b ≫ diff = ((v ≫ f) * (w ≫ f)⁻¹).left)
    (W : Z.Opens) (hp : W ≤ p ⁻¹ᵁ V) (hq : W ≤ q ⁻¹ᵁ V)
    (hD : W ≤ diff ⁻¹ᵁ chart.U) (hΔ : V ≤ Δ ⁻¹ᵁ W) (r : Fin n → Γ(Z,W))
    (hr : ∀ i, diff.appLE chart.U W hD (chart.coord i) =
      (p.appLE V W hp s - q.appLE V W hq s) * r i)
    (i : Fin n) (B : X.left.Opens) [Nonempty B] (hb : (x z).left (⊥ : PrimeSpectrum L) ∈ B) (u : Γ(X.left,B))
    (hu : X.left.germToFunctionField V (Δ.appLE W V hΔ (r i)) = X.left.germToFunctionField B u)
    (v : Fin n → L)
    (hv : HasDerivAt (fun w => A.trivialExtension.ambientCoord chart
      (Additive.ofMul (x w ≫ f) - Additive.ofMul (x z ≫ f))) v z) :
    v i = sectionValue B u (x z).left hb := by
  obtain ⟨m,h₁,h₂,hd⟩ := stollPointPair X U hU x hx A f Z p q Δ hpb d₁ d₂
  let g := fun w => ambientEval U (x w) (hx w)
  let pair := diagonalPair g m
  have ht' : ∀ᶠ w in 𝓝 z, ∃ hw : (x w).left (⊥ : PrimeSpectrum L) ∈ V,
      sectionValue V s (x w).left hw = w := by
    filter_upwards [stollArcValue X U hU x hx z hc hz V s t hs,ht] with w hw he
    obtain ⟨h,e⟩ := hw
    exact ⟨h,e.trans he⟩
  obtain ⟨hV,_⟩ := ht'.self_of_nhds
  have hw : pair z z (⊥ : PrimeSpectrum L) ∈ W := by
    rw [show pair z z = (x z).left ≫ Δ from hd z]
    exact hΔ hV
  obtain ⟨hw',hc'⟩ := stollPointPairContinuous g m W r z hc hw
  have der := stollPointDerivative X V x z s ht' A.trivialExtension chart
    (fun w => Additive.ofMul (x w ≫ f)) Z W p q diff hp hq hD r hr pair h₁ h₂
    (fun w b => hglobal _ (x w) (x b) _ (h₁ w b) (h₂ w b)) hw' hc'
  have e := congrFun (hv.unique der) i
  have ei := stollGenericValueEq X (x z) hz V B hV hb (Δ.appLE W V hΔ (r i)) u hu
  refine e.trans ?_
  change diagonalValue W (r i) (pair z z) = _
  have hmem : ((x z).left ≫ Δ) (⊥ : PrimeSpectrum L) ∈ W := hΔ hV
  rw [show pair z z = (x z).left ≫ Δ from hd z,diagonalValue]
  split
  case isFalse no => exact (no hmem).elim
  exact (sectionValue_pullLE Δ W V hΔ (r i) (x z).left hV).symm.trans ei

end Q484.Curve
