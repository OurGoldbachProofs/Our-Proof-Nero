import Q473Plus.IntegralTypes
import Q473.Main.JacobianClaim

namespace Q473Plus
open Q473.Main Q473.Variety Q473.Fields Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height

variable {g d : ℕ}

theorem geometric_of_field_prime (hp : FieldPrimeClaim g d) : PrimeClaim g d := by
  obtain ⟨S,hS,H⟩ := hp
  refine ⟨S,hS,?_⟩
  intro K _ _ A hg hd hc p prime hnot x hx he
  let e := A.fieldTorsionEquiv (solvableClosure K)
  obtain ⟨y,hy⟩ := e.surjective ⟨x,hx⟩
  have hy0 : p • y = 0 := by
    apply e.injective
    rw [map_nsmul,hy,map_zero]
    exact Subtype.ext he
  have hz : y = 0 := Subtype.ext
    (H K A hg hd hc p prime hnot y.val (congrArg (fun z : A.fieldTorsion (solvableClosure K) => z.val) hy0))
  rw [hz,map_zero] at hy
  exact congrArg (fun z : torsionOver A (solvableClosure K) => z.val) hy.symm

theorem geometric_of_field_card {h : ℕ} (hc : FieldCardinalityClaim g d h) :
    CardinalityClaim g d h := by
  obtain ⟨c,b⟩ := hc
  refine ⟨c,?_⟩
  intro K _ _ A hg hd hcm
  obtain ⟨hf,hc⟩ := b K A hg hd hcm
  let e := (A.fieldTorsionEquiv (solvableLayer K h)).symm
  exact ⟨Finite.of_injective e e.injective,(Nat.card_congr e.toEquiv).trans_le hc⟩

theorem rigidity_from_original_and_images (hg : 0 < g) (hd : 0 < d)
    (jacobian : FixedRelativeJacobian) (serre : SerreHyperplaneHilbert)
    (goel : GoelTheorem) (analytic : GeometricUniformisation)
    (semisimple : GroundSemisimplicity) (lattices : OrderLatticeFiniteness)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (images : ∀ p : ℕ, ∀ [hp : Fact p.Prime], IntegralTypes g d p) :
    FilteredFiniteness g d := by
  obtain ⟨a,b⟩ := solvable_torsion_of_jacobian hg hd jacobian serre goel analytic
    semisimple lattices poincare quotients
  exact rigidity_of_integral_types (geometric_of_field_prime a)
    (fun h => geometric_of_field_card (b h)) images

end Q473Plus
