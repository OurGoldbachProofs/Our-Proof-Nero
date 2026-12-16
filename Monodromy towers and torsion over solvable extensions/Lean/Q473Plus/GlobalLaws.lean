import Q473Plus.FixedStability
import Q473Plus.OriginalBridge

namespace Q473Plus
open Q473.Main Q473.Variety Q473.Fields Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height
variable {g d : ℕ}

theorem global_laws (hg : 0 < g) (hd : 0 < d)
    (jacobian : FixedRelativeJacobian) (serre : SerreHyperplaneHilbert)
    (goel : GoelTheorem) (analytic : GeometricUniformisation)
    (semisimple : GroundSemisimplicity) (lattices : OrderLatticeFiniteness)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (images : ∀ p : ℕ, ∀ [hp : Fact p.Prime], IntegralTypes g d p)
    (spectra : ∀ i : Member g d, ∀ p : ℕ, p.Prime → LocalSpectrum i.variety p) :
    FilteredFiniteness g d ∧
    (∃ n, ∀ i : Member g d, ∀ p : ℕ, p.Prime → SpectrumBound i p n) ∧
    ∀ i : Member g d, LogLaw (fun h =>
      Real.log (Nat.card (i.variety.fieldTorsion (solvableLayer i.K h)))) := by
  obtain ⟨a,b⟩ := solvable_torsion_of_jacobian hg hd jacobian serre goel analytic
    semisimple lattices poincare quotients
  have ps := geometric_of_field_prime a
  have cards := fun h => geometric_of_field_card (b h)
  have fin := rigidity_of_integral_types ps cards images
  refine ⟨fin,uniform_spectrum fin ps spectra,?_⟩
  intro i
  letI : ∀ h, Finite (torsionOver i.variety (solvableLayer i.K h)) := by
    intro h
    obtain ⟨_,bound⟩ := cards h
    exact (bound i.K i.variety i.dimension i.degree i.nonCM).1
  obtain ⟨S,hp,hs⟩ := ps
  have supp : ∀ p : ℕ, p.Prime → p ∉ S → ∀ x : SolTorsion i.variety, p • x = 0 → x = 0 := by
    intro p h hm x hx
    exact Subtype.ext (hs i.K i.variety i.dimension i.degree i.nonCM p h hm x.val
      x.property (congrArg Subtype.val hx))
  apply logLaw_congr (fixed_law i.variety S hp supp (fun p h => spectra i p (hp p h)))
  apply Filter.Eventually.of_forall
  intro h
  rw [Nat.card_congr (i.variety.fieldTorsionEquiv (solvableLayer i.K h)).toEquiv]

end Q473Plus
