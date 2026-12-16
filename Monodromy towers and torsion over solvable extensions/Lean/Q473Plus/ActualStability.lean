import Q473Plus.CoreStability
namespace Q473Plus
open Q473.Main Q473.Variety Q473.Fields Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height Exact UniformBombieriLang.UniformPoints.PointBounds
variable {g d : ℕ}

theorem actual_core_stability (hg : 0 < g) (hd : 0 < d)
    (jacobian : FixedRelativeJacobian) (serre : SerreHyperplaneHilbert)
    (goel : GoelTheorem) (analytic : GeometricUniformisation)
    (semisimple : GroundSemisimplicity) (lattices : OrderLatticeFiniteness)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (faltings : TateSemisimplicity) (refs : ∀ p : ℕ, ∀ [Fact p.Prime], FreeLieReferences p)
    (i : Member g d) :
    (∃ n, ∀ k ≥ n, layers i.variety k = layers i.variety n) ↔
      ∀ p : ℕ, ∀ [Fact p.Prime], coreSpace (actualImage analytic p i) = ⊥ := by
  obtain ⟨a,b⟩ := solvable_torsion_of_jacobian hg hd jacobian serre goel analytic
    semisimple lattices poincare quotients
  have ps := geometric_of_field_prime a
  have cards := fun h => geometric_of_field_card (b h)
  letI : ∀ h, Finite (torsionOver i.variety (solvableLayer i.K h)) := by
    intro h
    obtain ⟨_,bound⟩ := cards h
    exact (bound i.K i.variety i.dimension i.degree i.nonCM).1
  obtain ⟨S,hp,hs⟩ := ps
  have supp : ∀ p : ℕ, p.Prime → p ∉ S → ∀ x : SolTorsion i.variety, p • x = 0 → x = 0 := by
    intro p h hm x hx
    exact Subtype.ext (hs i.K i.variety i.dimension i.degree i.nonCM p h hm x.val
      x.property (congrArg Subtype.val hx))
  constructor
  · intro h p hp'
    letI : ∀ h, Finite (layers i.variety h) := fun h =>
      Finite.of_injective (layerEquiv i.variety h) (layerEquiv i.variety h).injective
    haveI := (stabilizes_iff_finite (layers i.variety) (layers_mono i.variety)
      (exhausts i.variety)).mp h
    exact (primary_core analytic i p faltings (refs p)).mp
      (Finite.of_injective (primaryPart (SolTorsion i.variety) p).subtype Subtype.val_injective)
  · intro h
    apply (stable_iff_primary_finite i.variety S hp supp).mpr
    intro p hm
    letI : Fact p.Prime := ⟨hp p hm⟩
    exact (primary_core analytic i p faltings (refs p)).mpr (h p)
end Q473Plus
