import Q473Plus.Surface.ResidualStandard

namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
open Filter Topology
open scoped commutatorElement

theorem one_curve_standard {I : Type*} [Fintype I] (q a L : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    {F : ℕ → Type*} [∀ p, Group (F p)] [∀ p, TopologicalSpace (F p)] [∀ p, CompactSpace (F p)]
    (ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* ∀ p, F p)
    (cont : Continuous ρ) (image : ρ.range.index = 2)
    (place : ∀ (p : ℕ) [Fact p.Prime], 
      standardPlace A p ((Pi.evalMonoidHom F p).comp ρ))
    (analytic : Q473.ModelBridge.GeometricUniformisation)
    (bch : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → SurfaceBCH p) :
    ∃ p : I → ℕ, Function.Injective p ∧ (∀ i, selectedPrime (q i) (p i)) ∧
      ∃ bound : ℕ, ∀ r : I → ℕ, (∀ i, bound ≤ r i) → ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧

        ∃ (_ : NumberField ↥E) (B : PullbackModel A (baseSpecMap E)), ∀ h : ℕ,
          Nat.card (torsionOver B.variety (solvableLayer ↥E h)) =
            ∏ i, (p i)^(4*r i*2^h-6*L i+(if h ≡ a i [MOD q i] then L i else 0)) := by
  obtain ⟨p,inj,good,d,realize⟩ := one_curve q a L hq A ρ cont image (fun p _ _ => place p)
    (fun l _ => residual_of_standard ρ (place l)) analytic bch
  refine ⟨p,inj,good,d,?_⟩
  intro r hr
  obtain ⟨E,fin,h⟩ := realize r hr
  letI : NumberField ↥E := NumberField.of_module_finite K E
  obtain ⟨B⟩ := exists_pullback_model A (baseSpecMap E)
  exact ⟨E,fin,inferInstance,B,h B⟩

end Q473Plus.Surface
