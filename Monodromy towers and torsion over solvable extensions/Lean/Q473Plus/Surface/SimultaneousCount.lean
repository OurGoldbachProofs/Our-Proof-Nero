import Q473Plus.Surface.SelectedPlace
import Q473Plus.Surface.AdelicField

namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
open Filter Topology
open scoped commutatorElement

theorem simultaneous_count {I : Type*} [Fintype I] (q a L : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    {F : ℕ → Type*} [∀ p, Group (F p)] [∀ p, TopologicalSpace (F p)] [∀ p, CompactSpace (F p)]
    (ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* ∀ p, F p)
    (cont : Continuous ρ) (image : ρ.range.index = 2)
    (place : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
      standardPlace A p ((Pi.evalMonoidHom F p).comp ρ))
    (analytic : Q473.ModelBridge.GeometricUniformisation)
    (bch : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → SurfaceBCH p) :
    ∃ p : I → ℕ, Function.Injective p ∧ (∀ i, selectedPrime (q i) (p i)) ∧
      ∃ bound : ℕ, ∀ r : I → ℕ, (∀ i, bound ≤ r i) → ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
        (∀ [NumberField ↥E] (B : PullbackModel A (baseSpecMap E)) (i : I) [Fact (p i).Prime]
          (h : ℕ), Nat.card (PrimaryTower B.variety (p i) h) =
            (p i)^(4*r i*2^h-6*L i+(if h ≡ a i [MOD q i] then L i else 0))) ∧
        ∀ l ∉ Set.range p, ∀ x y : F l, ∃ g : E.fixingSubgroup, ρ g.val l = ⁅x,y⁆ := by
  obtain ⟨p,inj,good,realize⟩ := simultaneousField q hq ρ cont image
  refine ⟨p,inj,good,?_⟩
  letI prime (i : I) : Fact (p i).Prime := ⟨(good i).2.1⟩
  have H (i : I) := selected_place A ((Pi.evalMonoidHom F (p i)).comp ρ)
    (place _ (good i).1) analytic (bch _ (good i).1) (good i) (hq i) (a i) (L i)
  obtain ⟨bound,hbound⟩ := eventually_atTop.1 (eventually_all.mpr H)
  refine ⟨bound,?_⟩
  intro r hr
  choose V hV using fun i => hbound (r i) (hr i) i
  obtain ⟨E,fin,images,away⟩ := realize V (fun i => (hV i).1) (fun i => (hV i).2.1)
  refine ⟨E,fin,?_,away⟩
  intro _ B i _ h
  exact (hV i).2.2 E B (images i) h

end Q473Plus.Surface


