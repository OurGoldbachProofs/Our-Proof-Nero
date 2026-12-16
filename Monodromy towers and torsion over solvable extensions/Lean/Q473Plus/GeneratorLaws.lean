import Q473Plus.BettiLaws
import Q473Plus.ActiveSpectrum
import Q473Plus.Exact.UniformInner
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Exact Matrix Filter Topology

variable {p g d : ℕ} [Fact p.Prime]

open Q473.DepthBridge Q473.Division Q473.CountBridge Q473.Height
open UniformBombieriLang.UniformPoints.PointBounds

inductive GeneratorFamily (analytic : GeometricUniformisation) (i : Member g d) (p : ℕ)
    [Fact p.Prime] : Prop where
  | compact
    {S I J : Type} [Finite S] [Fintype I] [Finite J]
    (A U : Matrix (Fin (2*g)) (Fin (2*g)) ℚ_[p]) (ua : U * A = 1)
    (u : ℕ → S) {q : ℕ} (hq : 0 < q) (cycle : ∀ᶠ n in atTop, u (n+q) = u n)
    (D : ℕ → I → ℤ) (ρ : I → ℚ) (β : I → ℕ → ℚ)
    (pos : ∀ k, 0 ≤ ρ k) (per : ∀ k, Function.Periodic (β k) q)
    (depth : ∀ k, ∀ᶠ n in atTop, (D n k : ℚ) = ρ k * 2^n + β k n)
    (T : Fin (2*g) → Finset I) (ht : ∀ j, (T j).Nonempty)
    (sorted : Monotone (fun j => (T j).inf' (ht j) ρ))
    (v : S → J → I → Fin (2*g) → ℚ_[p]) (t : I → Fin (2*g))
    (active : ∀ k, k ∈ T (t k))
    (gen : ∀ᶠ n in atTop, (integralCoinvariants (LayerCoordinates.representation (Gal i.K)
        (actualCoordinates analytic p i)).range n).map integralInclusion =
      Submodule.span ℤ_[p] (Set.range fun j => ∑ k, (p : ℚ_[p]) ^ D n k • v (u n) j k))
    (support : ∀ s j k l, (U *ᵥ v s j k) l ≠ 0 → T l = T (t k))
    {X : Type} [TopologicalSpace X] [CompactSpace X]
    (M : X → X → Matrix (Fin (2*g)) (Fin (2*g)) ℤ_[p])
    (cont : ∀ x, Continuous fun y => (M x y).det)
    (basis : ∀ x, (M x x).det ≠ 0)
    (inc : ∀ᶠ n in atTop, ∃ y, ∀ x z, integralInclusion (M x y *ᵥ z) ∈
      ((integralCoinvariants (LayerCoordinates.representation (Gal i.K)
        (actualCoordinates analytic p i)).range n).map integralInclusion).map
          ((Matrix.toLin' (diagonal (fun j => (p : ℚ_[p]) ^ (-((T j).inf' (ht j) (D n)))) * U)).restrictScalars
            ℤ_[p])) : GeneratorFamily analytic i p

theorem GeneratorFamily.spectrum {analytic : GeometricUniformisation} {i : Member g d}
    (h : GeneratorFamily analytic i p)
    [∀ n, Finite (torsionOver i.variety (solvableLayer i.K n))] :
    LocalSpectrum i.variety p := by
  letI : ∀ n, Finite (PrimaryTower i.variety p n) := fun n => primaryFinite i.variety p n
  cases h with
  | compact A U ua u hq cycle D ρ β pos per depth T ht sorted v t active gen support M cont basis inc =>
    obtain ⟨W,hw,inside⟩ := uniform_inner M cont basis _ inc
    exact active_spectrum analytic i A U ua u hq cycle D ρ β pos per depth T ht sorted v t
      active gen support W hw inside

theorem global_laws_from_generators (hg : 0 < g) (hd : 0 < d)
    (jacobian : FixedRelativeJacobian) (serre : SerreHyperplaneHilbert)
    (goel : GoelTheorem) (analytic : GeometricUniformisation)
    (semisimple : GroundSemisimplicity) (lattices : OrderLatticeFiniteness)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (lang : Uniform) (families : ∀ p : ℕ, ∀ [hp : Fact p.Prime], BettiFamily g d p analytic)
    (gen : ∀ i : Member g d, ∀ p : ℕ, ∀ [Fact p.Prime], GeneratorFamily analytic i p) :
    FilteredFiniteness g d ∧
    (∃ n, ∀ i : Member g d, ∀ p : ℕ, p.Prime → SpectrumBound i p n) ∧
    ∀ i : Member g d, LogLaw (fun h =>
      Real.log (Nat.card (i.variety.fieldTorsion (solvableLayer i.K h)))) := by
  apply global_laws_from_betti hg hd jacobian serre goel analytic semisimple lattices
    poincare quotients lang families
  intro i p hp
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨_,b⟩ := solvable_torsion_of_jacobian hg hd jacobian serre goel analytic
    semisimple lattices poincare quotients
  letI : ∀ h, Finite (torsionOver i.variety (solvableLayer i.K h)) := by
    intro h
    obtain ⟨_,bound⟩ := geometric_of_field_card (b h)
    exact (bound i.K i.variety i.dimension i.degree i.nonCM).1
  exact (gen i p).spectrum
end Q473Plus
