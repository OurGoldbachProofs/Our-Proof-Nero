import Q473Plus.ActualSpectrum
import Q473Plus.BettiLaws
namespace Q473Plus
open Q473.Main Q473.Variety Q473.Fields Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height Exact UniformBombieriLang.UniformPoints.PointBounds
variable {g d : ℕ}

theorem actual_fixed_law (hg : 0 < g) (hd : 0 < d)
    (jacobian : FixedRelativeJacobian) (serre : SerreHyperplaneHilbert)
    (goel : GoelTheorem) (analytic : GeometricUniformisation)
    (semisimple : GroundSemisimplicity) (lattices : OrderLatticeFiniteness)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (faltings : TateSemisimplicity) (refs : ∀ p : ℕ, ∀ [Fact p.Prime], FreeLieReferences p)
    (i : Member g d) :
    (∀ p : ℕ, p.Prime → LocalSpectrum i.variety p) ∧
    LogLaw (fun h => Real.log (Nat.card (i.variety.fieldTorsion (solvableLayer i.K h)))) := by
  obtain ⟨a,b⟩ := solvable_torsion_of_jacobian hg hd jacobian serre goel analytic
    semisimple lattices poincare quotients
  have ps := geometric_of_field_prime a
  have cards := fun h => geometric_of_field_card (b h)
  letI : ∀ h, Finite (torsionOver i.variety (solvableLayer i.K h)) := by
    intro h
    obtain ⟨_,bound⟩ := cards h
    exact (bound i.K i.variety i.dimension i.degree i.nonCM).1
  have spectra (p : ℕ) (hp : p.Prime) : LocalSpectrum i.variety p := by
    letI : Fact p.Prime := ⟨hp⟩
    letI : ∀ n, Finite (PrimaryTower i.variety p n) := fun n => primaryFinite i.variety p n
    exact actual_spectrum analytic i faltings (refs p)
  refine ⟨spectra,?_⟩
  obtain ⟨S,hp,hs⟩ := ps
  have supp : ∀ p : ℕ, p.Prime → p ∉ S → ∀ x : SolTorsion i.variety, p • x = 0 → x = 0 := by
    intro p h hm x hx
    exact Subtype.ext (hs i.K i.variety i.dimension i.degree i.nonCM p h hm x.val
      x.property (congrArg Subtype.val hx))
  apply logLaw_congr (fixed_law i.variety S hp supp (fun p h => spectra p (hp p h)))
  apply Filter.Eventually.of_forall
  intro h
  rw [Nat.card_congr (i.variety.fieldTorsionEquiv (solvableLayer i.K h)).toEquiv]

theorem actual_global_laws (hg : 0 < g) (hd : 0 < d)
    (jacobian : FixedRelativeJacobian) (serre : SerreHyperplaneHilbert)
    (goel : GoelTheorem) (analytic : GeometricUniformisation)
    (semisimple : GroundSemisimplicity) (lattices : OrderLatticeFiniteness)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (lang : Uniform) (families : ∀ p : ℕ, ∀ [hp : Fact p.Prime], BettiFamily g d p analytic)
    (faltings : TateSemisimplicity) (refs : ∀ p : ℕ, ∀ [Fact p.Prime], FreeLieReferences p) :
    FilteredFiniteness g d ∧
    (∃ n, ∀ i : Member g d, ∀ p : ℕ, p.Prime → SpectrumBound i p n) ∧
    ∀ i : Member g d, LogLaw (fun h =>
      Real.log (Nat.card (i.variety.fieldTorsion (solvableLayer i.K h)))) := by
  exact global_laws_from_betti hg hd jacobian serre goel analytic semisimple lattices
    poincare quotients lang families (fun i =>
      (actual_fixed_law hg hd jacobian serre goel analytic semisimple lattices
        poincare quotients faltings refs i).1)
end Q473Plus
