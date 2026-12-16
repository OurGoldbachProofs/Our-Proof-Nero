import Q484.Height.EllipticLift
import Q484.Height.OrientedWeil
import Q484.Height.SemiabelianImage

namespace Q484.Height

variable {I Γ L E A : Type} [LinearOrder I] [Fintype I] [Group Γ] [Field L]
  [IsAlgClosed L] [AddCommGroup E] [AddCommGroup A] [DistribMulAction Γ E]
  [DistribMulAction Γ A] (N : ℕ) [Fact N.Prime]

/-- The pure data are a basis for one elliptic torsion group, one
orientation for the Weil pairing, and a generator for the roots of unity.
The Kummer differences occur on the elliptic curve itself. -/
theorem elliptic_marked_image
    (i : (PairIndex I → Additive Lˣ) →+ E) (p : E →+ (I → A))
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (exactness : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (comm : ∀ (g : Γ) y, p (g • y) = g • p y)
    (root : killedBy N (Additive Lˣ) ≃+ ZMod N)
    (basis : killedBy N A ≃+ (ZMod N × ZMod N))
    (R : E) (q : I → A) (hq : N • q = p R) (fixed : ∀ g : Γ, g • R = R)
    (n : ℤ) (hn : (n : ZMod N) ≠ 0) (ht : (2 : ZMod N) ≠ 0)
    (B : (ZMod N × ZMod N) →ₗ[ZMod N] (ZMod N × ZMod N) →ₗ[ZMod N] ZMod N)
    (alt : ∀ v, B v v = 0) (perfect : ∀ v, (∀ w, B v w = 0) → v = 0)
    (pair : PairIndex I → killedBy N E →+ ((ZMod N × (ZMod N × ZMod N)) →+ ZMod N))
    (weil : ∀ j y w, pair j y (0,w) =
      B (coordinateKilledBy N I basis (torsionProjection N p y) j.val.1) w)
    (toric : ∀ j z, pair j (torsionProjection N i z) (1,0) =
      -coordinateKilledBy N (PairIndex I) root z j)
    (pure : ∀ (g : Γ) (y : A), N • y = 0 → g • y = y)
    (u : Γ → I → ZMod N × ZMod N) (kummer : Function.Surjective u)
    (diff : ∀ g j, g • q j - q j = (basis.symm (u g j)).val)
    (dual : ∀ (g : Γ) j y, pair j (torsionTranslate N g y)
      (1,u g j.val.2) = pair j y (1,0)) :
    ∃ (Q : E) (b : killedBy N E ≃+ TorsionCoords I N)
      (hs : N • (n • Q) = n • R) (fixed' : ∀ g : Γ, g • (n • R) = n • R),
      N • Q = R ∧ p Q = q ∧
      (∀ y, (b y).1 = coordinateKilledBy N I basis (torsionProjection N p y)) ∧
      (∀ z, b (torsionProjection N i z) = (0,coordinateKilledBy N (PairIndex I) root z)) ∧
      ∀ (v : I → ZMod N × ZMod N) (c : PairIndex I → ZMod N), ∃ g : Γ,
        ∀ y, withPureCopies (markedInBasis N (n • R) fixed'
          (mOneBasis N (n • R) (n • Q) hs b)) g y =
          heisenberg (B (1,0) (0,1)) (n : ZMod N) v c y := by
  have divides := splitTorus_divisible (L := L) (J := PairIndex I) N
    (Fact.out : N.Prime).pos
  obtain ⟨Q,hQ,hpQ⟩ := lift_division_point N i p hp exactness divides R q hq
  have hd (g : Γ) : coordinateKilledBy N I basis
      (torsionProjection N p (divisionCocycle N R Q hQ fixed g)) = u g := by
    exact projected_coordinate N p comm R Q hQ fixed q hpQ basis g (u g) (diff g)
  have hfix (g : Γ) (y : I → A) (hy : N • y = 0) : g • y = y := by
    funext j
    exact pure g (y j) (congrFun hy j)
  obtain ⟨b,hs,fixed',hb,hc,full⟩ := semiabelian_image N i p hi hp exactness divides
    (coordinateKilledBy N (PairIndex I) root) (coordinateKilledBy N I basis)
    R Q hQ fixed _ (oriented_weil_nonzero B alt perfect) n hn ht pair
    (fun j y w => (weil j y w).trans (oriented_weil B alt _ w)) toric
    (pure_projection N p comm hfix) (by simpa only [hd] using kummer)
    (by intro g j y; rw [hd,dual])
  exact ⟨Q,b,hs,fixed',hQ,hpQ,hb,hc,full⟩

end Q484.Height

