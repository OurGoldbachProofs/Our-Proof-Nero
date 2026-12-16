import Q484.Curve.GeneratedThreshold
import Q484.Curve.CurvePower
import Q484.Curve.StollFixedOrders

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local Q484.Rank Module
open scoped Classical CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski sectionAlgebra
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

theorem generatingPullInjective {F K : Type} [Field F] [CharZero F] [IsAlgClosed F]
    [Field K] [Algebra F K] (p : ℕ) [Fact p.Prime] (L : Type)
    [NontriviallyNormedField L] [CompleteSpace L] [CharZero L] [NormedAlgebra ℚ_[p] L] [Algebra F L]
    (X : Over (Spec (.of F))) [LocallyOfFiniteType X.hom] [IsIntegral X.left]
    (U : X.left.Opens) [Nonempty U] [IsDomain Γ(X.left,U)] [Algebra Γ(X.left,U) K]
    [IsFractionRing Γ(X.left,U) K] [IsScalarTower F Γ(X.left,U) K]
    (t : Γ(X.left,U)) (δ : Derivation F K K) (hu : δ (algebraMap Γ(X.left,U) K t) = 1)
    (A₀ : AbelianVariety F) [IsIntegral A₀.variety.left] {g : ℕ}
    (C₀ : A₀.parameters (Fin g)) (good₀ : A₀.goodParameters C₀) (hC : IsAffineOpen C₀.U)
    (morph : X ⟶ A₀.variety)
    (gen : Dense (AddSubgroup.closure (Set.range fun z :
        (fieldSource F ⟶ X) × (fieldSource F ⟶ X) =>
      (Additive.ofMul (z.1 ≫ morph) : A₀.points) - Additive.ofMul (z.2 ≫ morph)) : Set A₀.points))
    (pull : Module.Dual F (Fin g → F) →ₗ[F] Module.Dual K (Derivation F K K))
    (h : IsMapDifferential X U t A₀ C₀ morph pull) : Function.Injective pull := by
  obtain ⟨Z,π₁,π₂,diff,Δ,hpb,d₁,d₂,hglobal,W,hp,hq,hD,hΔ,r,hr,rfl⟩ := h
  obtain ⟨Y,pro,hft,hi,⟨pow⟩⟩ := curve_power X g
  letI : ∀ i, IsDominant (pro i).left := powerProjectionDominant pro pow
  letI : IsDominant (sumPowerMap A₀ pro morph).left :=
    sumPowerMap_dominant A₀ pro morph pow (curve_sum_dense X A₀ morph gen C₀ good₀)
  obtain ⟨ev,hev⟩ := curve_dominant_sum_open p L X U morph C₀ good₀ hC
    pro (sumPowerMap A₀ pro morph) rfl Z π₁ π₂ diff Δ hpb d₁ d₂ hglobal W hD hΔ
  have hres : (Δ.appLE W U hΔ).hom (π₁.appLE U W hp t - π₂.appLE U W hq t) = 0 := by
    rw [map_sub]
    apply sub_eq_zero.mpr
    have he : π₁.appLE U W hp ≫ Δ.appLE W U hΔ = π₂.appLE U W hq ≫ Δ.appLE W U hΔ := by
      rw [Scheme.Hom.appLE_comp_appLE,Scheme.Hom.appLE_comp_appLE]
      have transport (a b : X.left ⟶ X.left) (e : a = b) (ha : U ≤ a ⁻¹ᵁ U) (hb : U ≤ b ⁻¹ᵁ U) :
          a.appLE U U ha = b.appLE U U hb := by subst b; rfl
      exact transport _ _ (d₁.trans d₂.symm) _ _
    exact ConcreteCategory.congr_hom he t
  have hz := diagonalDualTangent (K := K) (Δ.appLE W U hΔ).hom _ hres
    (fun i => diff.appLE C₀.U W hD (C₀.coord i)) r hr ev hev
  exact diagonalForms_injective _ _ δ hu hz

noncomputable def stollQuotientPull {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (S : Submodule k V) (φ : Module.Dual k V →ₗ[k] W) :
    Module.Dual k (V ⧸ S) →ₗ[k] W := φ.comp S.mkQ.dualMap

theorem stollQuotientPull_injective {k V W Z : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]
    (S : Submodule k V) (φ : Module.Dual k V →ₗ[k] W) (generic : W →ₗ[k] Z)
    (hi : Function.Injective (generic.comp φ)) : Function.Injective (stollQuotientPull S φ) := by
  intro u v h
  have eq : S.mkQ.dualMap u = S.mkQ.dualMap v := hi (congrArg generic h)
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := S.mkQ_surjective x
  exact DFunLike.congr_fun eq y

end Q484.Curve
