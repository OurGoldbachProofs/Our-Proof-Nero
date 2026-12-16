import Q473Plus.Surface.ProductCard
import Q473Plus.Surface.NoOtherPrime
import Q473Plus.Surface.SimultaneousCount
import Q473Plus.Surface.SelectedPlace
import Q473Plus.Surface.AdelicField

namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
open Filter Topology
open scoped commutatorElement

theorem one_curve {I : Type*} [Fintype I] (q a L : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    {F : ℕ → Type*} [∀ p, Group (F p)] [∀ p, TopologicalSpace (F p)] [∀ p, CompactSpace (F p)]
    (ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* ∀ p, F p)
    (cont : Continuous ρ) (image : ρ.range.index = 2)
    (place : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
      standardPlace A p ((Pi.evalMonoidHom F p).comp ρ))
    (res : ∀ (l : ℕ) [Fact l.Prime], residualPlace A l ρ)
    (analytic : Q473.ModelBridge.GeometricUniformisation)
    (bch : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → SurfaceBCH p) :
    ∃ p : I → ℕ, Function.Injective p ∧ (∀ i, selectedPrime (q i) (p i)) ∧
      ∃ bound : ℕ, ∀ r : I → ℕ, (∀ i, bound ≤ r i) → ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧

        ∀ [NumberField ↥E] (B : PullbackModel A (baseSpecMap E)) (h : ℕ),
          Nat.card (torsionOver B.variety (solvableLayer ↥E h)) =
            ∏ i, (p i)^(4*r i*2^h-6*L i+(if h ≡ a i [MOD q i] then L i else 0)) := by
  obtain ⟨p,inj,good,bound,realize⟩ := simultaneous_count q a L hq A ρ cont image place analytic bch
  refine ⟨p,inj,good,bound,?_⟩
  intro r hr
  obtain ⟨E,fin,counts,away⟩ := realize r hr
  refine ⟨E,fin,?_⟩
  intro _ B h
  apply product_card B.variety p inj (fun i => (good i).2.1) _ h
    (fun i => 4*r i*2^h-6*L i+(if h ≡ a i [MOD q i] then L i else 0))
  · intro i
    letI : Fact (p i).Prime := ⟨(good i).2.1⟩
    exact counts B i h
  · intro l hl out
    letI : Fact l.Prime := ⟨hl⟩
    exact no_other_prime ρ E B (res l) (away l out)

end Q473Plus.Surface
