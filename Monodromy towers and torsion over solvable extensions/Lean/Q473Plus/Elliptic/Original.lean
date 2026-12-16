import Q473Plus.Elliptic.Member

namespace Q473Plus.Elliptic.Theta
open Filter Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height

theorem elliptic_of_original {d : ℕ} (hd : 0 < d)
    (jacobian : FixedRelativeJacobian) (serre : SerreHyperplaneHilbert)
    (goel : GoelTheorem) (analytic : GeometricUniformisation)
    (semisimple : GroundSemisimplicity) (lattices : OrderLatticeFiniteness)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (i : Member 1 d) :
    Two (fun h => Real.log (Nat.card (torsionOver i.variety (solvableLayer i.K h)))) ∧
    ∀ p : ℕ, p.Prime →
      ∃ (a : ℕ → Fin 2 → ℕ) (r : Fin 2 → ℚ) (b : Fin 2 → ℕ → ℚ),
        (∀ j, Monotone (a j)) ∧ (∀ k, Function.Periodic (b k) 2) ∧
        ∀ᶠ j in atTop, Nonempty (PrimaryTower i.variety p j ≃+ (∀ k, ZMod (p ^ a j k))) ∧
          ∀ k, (a j k : ℚ) = r k * 2^j + b k j := by
  obtain ⟨primes,cards⟩ := solvable_torsion_of_jacobian (show 0 < 1 by decide) hd
    jacobian serre goel analytic semisimple lattices poincare quotients
  have fin : ∀ n, Finite (torsionOver i.variety (solvableLayer i.K n)) := by
    intro n
    obtain ⟨_,bound⟩ := geometric_of_field_card (cards n)
    exact (bound i.K i.variety i.dimension i.degree i.nonCM).1
  constructor
  · obtain ⟨S,hp,hs⟩ := geometric_of_field_prime primes
    apply memberTwo analytic i S hp
    intro p h hm x hx
    exact Subtype.ext (hs i.K i.variety i.dimension i.degree i.nonCM p h hm x.val
      x.property (congrArg Subtype.val hx))
  · intro p hp
    have : Fact p.Prime := ⟨hp⟩
    have : ∀ n, Finite (PrimaryTower i.variety p n) := fun n => primaryFinite i.variety p n
    exact (elliptic (p := p) i.variety (actualCoordinates analytic p i)).1

end Q473Plus.Elliptic.Theta
