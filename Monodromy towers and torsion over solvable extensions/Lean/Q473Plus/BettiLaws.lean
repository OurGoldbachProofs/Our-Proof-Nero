import Q473Plus.BettiTypes
import Q473Plus.GlobalLaws
open UniformBombieriLang.UniformPoints.PointBounds
namespace Q473Plus
open Q473.Main Q473.Variety Q473.Fields Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height
variable {g d : ℕ}

open Q473.PrimeBridge
inductive BettiFamily (g d p : ℕ) [Fact p.Prime] (analytic : GeometricUniformisation) : Prop where
  | family
    (dual : ∀ i : Member g d, Gal i.K →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    {X : Type}
    (k : X → Type) [∀ x, Field (k x)] [∀ x, NumberField (k x)]
    (τ : ∀ x, (AlgebraicClosure (k x) ≃ₐ[k x] AlgebraicClosure (k x)) →* (Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]))
    (cont : ∀ x, Continuous (τ x))
    {B : Type} [Field B] [IsAlgClosed B] [CharZero B]
    (t : Set B) (ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) B)
    [IsGalois K B] (r : ℕ) (hr : Module.rank (IntermediateField.adjoin ℚ t) K ≤ r)
    (deg : X → ℕ) (bound : ∀ x, deg x ≤ d)
    (real : ∀ j : Fin (d+1), BettiRealization
      (fun x : {x // deg x = j.val} => (τ x.val).range) t K)
    (fibres : ∀ i, ∃ (x : X) (E : IntermediateField (k x) (AlgebraicClosure (k x)))
      (_ : FiniteDimensional (k x) E), Module.finrank (k x) E ≤ d ∧
      ∃ b : (Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]), ((MulAut.conj b).toMonoidHom.comp (zarhinRep analytic i (dual i))).range =
        E.fixingSubgroup.map (τ x)) : BettiFamily g d p analytic

theorem BettiFamily.integral {p : ℕ} [Fact p.Prime] {analytic : GeometricUniformisation}
    (h : BettiFamily g d p analytic) (lang : Uniform) : IntegralTypes g d p := by
  cases h with
  | family dual k τ cont t ht K r hr deg bound real fibres =>
    exact integralTypes_of_betti analytic dual k τ cont lang t ht K r hr deg bound real fibres

theorem global_laws_from_betti (hg : 0 < g) (hd : 0 < d)
    (jacobian : FixedRelativeJacobian) (serre : SerreHyperplaneHilbert)
    (goel : GoelTheorem) (analytic : GeometricUniformisation)
    (semisimple : GroundSemisimplicity) (lattices : OrderLatticeFiniteness)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (lang : Uniform) (families : ∀ p : ℕ, ∀ [hp : Fact p.Prime], BettiFamily g d p analytic)
    (spectra : ∀ i : Member g d, ∀ p : ℕ, p.Prime → LocalSpectrum i.variety p) :
    FilteredFiniteness g d ∧
    (∃ n, ∀ i : Member g d, ∀ p : ℕ, p.Prime → SpectrumBound i p n) ∧
    ∀ i : Member g d, LogLaw (fun h =>
      Real.log (Nat.card (i.variety.fieldTorsion (solvableLayer i.K h)))) := by
  exact global_laws hg hd jacobian serre goel analytic semisimple lattices poincare quotients
    (fun p _ => (families p).integral lang) spectra
end Q473Plus
