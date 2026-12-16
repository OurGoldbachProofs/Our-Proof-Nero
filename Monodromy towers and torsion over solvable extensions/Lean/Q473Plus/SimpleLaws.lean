import Q473Plus.Exact.ActiveSimple
import Q473Plus.Exact.BlockSpan
import Q473Plus.Exact.PhaseRational
import Q473Plus.Exact.PhaseInner
import Q473Plus.Exact.ProjectedFamily
import Q473Plus.BettiLaws
import Q473Plus.ActiveSpectrum
import Q473Plus.Exact.UniformInner
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Exact Matrix Filter Topology

variable {p g d : ℕ} [Fact p.Prime]

open Q473.DepthBridge Q473.Division Q473.CountBridge Q473.Height
open UniformBombieriLang.UniformPoints.PointBounds

inductive SimpleData (analytic : GeometricUniformisation) (i : Member g d) (p : ℕ)
    [Fact p.Prime] : Prop where
  | compact
    {S I J K : Type} [Finite S] [Fintype I] [Fintype J] [Fintype K]
    (A U : Matrix (Fin (2*g)) (Fin (2*g)) ℚ_[p]) (ua : U * A = 1)
    (u : ℕ → S) {q : ℕ} (hq : 0 < q) (cycle : ∀ᶠ n in atTop, u (n+q) = u n)
    (D : ℕ → I → ℤ) (ρ : I → ℚ) (β : I → ℕ → ℚ)
    (pos : ∀ k, 0 ≤ ρ k) (per : ∀ k, Function.Periodic (β k) q)
    (depth : ∀ k, ∀ᶠ n in atTop, (D n k : ℚ) = ρ k * 2^n + β k n)
    (T : Fin (2*g) → Finset I) (ht : ∀ j, (T j).Nonempty)
    (sorted : Monotone (fun j => (T j).inf' (ht j) ρ))
    (v : S → K ⊕ (J × Fin (2*g)) → I → Fin (2*g) → ℚ_[p]) (t : I → Fin (2*g))
    (active : ∀ k, k ∈ T (t k))
    (gen : ProjectedFamily (LayerCoordinates.representation (Gal i.K)
        (actualCoordinates analytic p i)).range u D v)
    (support : ∀ s j k l, (U *ᵥ v s j k) l ≠ 0 → T l = T (t k))
    [DecidableEq I]
    (separate : ∀ s l k, isolate l (U *ᵥ v s k l) ∈ Submodule.span ℚ_[p]
      (Set.range fun j m => U *ᵥ v s j m))
    {Y : Type} (act : Y → Module.End ℚ_[p] (Fin (2*g) → ℚ_[p]))
    (W : Fin (2*g) → Submodule ℚ_[p] (Fin (2*g) → ℚ_[p]))
    (mem : ∀ j, Pi.single j (1 : ℚ_[p]) ∈ W j)
    (simple : ∀ j, ∀ M : Submodule ℚ_[p] (Fin (2*g) → ℚ_[p]), M ≤ W j →
      (∀ a x, x ∈ M → act a x ∈ M) → M = ⊥ ∨ M = W j)
    (nonzero : ∀ s j, ∀ l ∈ T j, ∃ x ∈ W j, x ∈ Submodule.span ℚ_[p] (Set.range fun k => U *ᵥ v s k l) ∧ x ≠ 0)
    (stable : ∀ j a x, x ∈ W j → act a x ∈ W j)
    (closed : ∀ s l a k, act a (U *ᵥ v s k l) ∈ Submodule.span ℚ_[p]
      (Set.range fun h => U *ᵥ v s h l)) :
    SimpleData analytic i p

theorem SimpleData.spectrum {analytic : GeometricUniformisation} {i : Member g d}
    (h : SimpleData analytic i p)
    [∀ n, Finite (torsionOver i.variety (solvableLayer i.K n))] :
    LocalSpectrum i.variety p := by
  letI : ∀ n, Finite (PrimaryTower i.variety p n) := fun n => primaryFinite i.variety p n
  cases h with
  | compact A U ua u hq cycle D ρ β pos per depth T ht sorted v t active gen support separate act W mem simple nonzero stable closed =>
    have full := fun s j l hl => active_simple (fun k => U *ᵥ v s k l) act (W j) _ (mem j)
      (simple j) (nonzero s j l hl) (stable j) (closed s l)
    have blocks := fun s j l hl => block_span (fun k m => U *ᵥ v s k m) l j (separate s l) (full s j l hl)
    obtain ⟨c,clear⟩ := phase_rational U T v blocks
    obtain ⟨W,hw,inside⟩ := phase_inner U D T ht _ c u v (gen.generates _) clear
    exact active_spectrum analytic i A U ua u hq cycle D ρ β pos per depth T ht sorted v t
      active (gen.generates _) support W hw inside

theorem global_laws_from_simple (hg : 0 < g) (hd : 0 < d)
    (jacobian : FixedRelativeJacobian) (serre : SerreHyperplaneHilbert)
    (goel : GoelTheorem) (analytic : GeometricUniformisation)
    (semisimple : GroundSemisimplicity) (lattices : OrderLatticeFiniteness)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (lang : Uniform) (families : ∀ p : ℕ, ∀ [hp : Fact p.Prime], BettiFamily g d p analytic)
    (gen : ∀ i : Member g d, ∀ p : ℕ, ∀ [Fact p.Prime], SimpleData analytic i p) :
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
