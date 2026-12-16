import Q473Plus.Cad.CosetFiber
import Q473Plus.Cad.FiberCoordinates

open UniformBombieriLang.BirationalTypes
open UniformBombieriLang.UniformPoints.PointBounds
open MvPolynomial Set

namespace Q473Plus.Cad

theorem coset_tower {k L : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [Field L] [Algebra k L] {n m : ℕ}
    {R S X G : Type*} [CommRing R] [Nontrivial R] [CommRing S] [IsDomain S]
    [Algebra R S] [Module.Finite R S] [Group G]
    (lang : Uniform) (t : Set k) (ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) k) [IsGalois K k]
    (d : ℕ) (hk : Module.rank (IntermediateField.adjoin ℚ t) K ≤ d)
    (ξ : Fin n → L) (w : Fin m → L) (hw : ∀ i, ∃ a b : MvPolynomial (Fin n) k,
      aeval ξ b ≠ 0 ∧ w i = aeval ξ a / aeval ξ b)
    (W : IntermediateField k L) (gen : W = IntermediateField.adjoin k (Set.range w))
    (hne : W ≠ ⊥) (hg : GeneralType k W)
    (q : MvPolynomial (Fin n) k →+* S) (surj : Function.Surjective q)
    (ker : RingHom.ker q = RingHom.ker (aeval (R := k) ξ))
    (base : X → R →+* k) (Z : ℕ → Set X)
    (hz : ∀ r : R, r ≠ 0 → ∃ j, ∀ x, base x r = 0 → x ∈ Z j)
    (σ : X → (k ≃ₐ[K] k) →* G) (T : Subgroup G)
    (B : X → Type*) [∀ x, CommRing (B x)] [∀ x, Algebra K (B x)]
    (e : ∀ x, (B x →ₐ[K] k) ≃ G ⧸ T)
    (equivariance : ∀ x, ∀ ω : k ≃ₐ[K] k, ∀ z, e x (ω.toAlgHom.comp z) = σ x ω • e x z)
    (v : X → S →+* k) (pull : ∀ x r, v x (algebraMap R S r) = base x r)
    (c : ∀ x, Fin n → B x) (coords : ∀ x i, v x (q (MvPolynomial.X i)) = (e x).symm (QuotientGroup.mk 1) (c x i))
    (const : ∀ x a, v x (q (C a)) = a) :
    ∃ j, ∀ x, (σ x).range ≤ T → x ∈ Z j := by
  letI : ∀ x, MulAction G (B x →ₐ[K] k) := fun x => fiberAction (e x)
  exact affine_tower lang t ht K d hk ξ w hw W gen hne hg q surj ker base Z hz σ T B
    (fun x => (e x).symm (QuotientGroup.mk 1)) (fun x => fiber_stabilizer (e x))
    (fun x ω => fiber_monodromy (σ x) (e x) (equivariance x) ω _)
    v pull c coords const

end Q473Plus.Cad
