import Q484.JointCrystal.CurvePureDouble
import Q484.Height.WeierstrassPure

namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine
attribute [local instance] primeFact
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]

noncomputable def curveDoublePure (D E : WeierstrassCurve.Affine K) (p : Nat.Primes)
    (c : killedBy p.val (Point (D.baseChange L)) ≃+ (ZMod p.val × ZMod p.val))
    (b : killedBy p.val (Point (E.baseChange L)) ≃+ (ZMod p.val × ZMod p.val)) :
    (L ≃ₐ[K] L) →* (PureCopies (ZMod p.val) ≃ₗ[ZMod p.val] PureCopies (ZMod p.val)) :=
  letI := weierstrassAction D L
  letI := weierstrassAction E L
  doublePure p.val c b

theorem curveDoublePure_apply (D E : WeierstrassCurve.Affine K) (p : Nat.Primes)
    (c : killedBy p.val (Point (D.baseChange L)) ≃+ (ZMod p.val × ZMod p.val))
    (b : killedBy p.val (Point (E.baseChange L)) ≃+ (ZMod p.val × ZMod p.val))
    (g : L ≃ₐ[K] L) (S T : Matrix (Fin 2) (Fin 2) (ZMod p.val)) :
    curveDoublePure D E p c b g (S,T) =
      (ellipticColumns D p c g S,ellipticColumns E p b g T) := rfl

theorem curveDoublePure_lift (D E : WeierstrassCurve.Affine K) (p : Nat.Primes)
    (c : killedBy p.val (Point (D.baseChange L)) ≃+ (ZMod p.val × ZMod p.val))
    (b : killedBy p.val (Point (E.baseChange L)) ≃+ (ZMod p.val × ZMod p.val))
    (A : Matrix (Fin 2) (Fin 2) (ZMod p.val))
    (h : ∃ g : L ≃ₐ[K] L, ∀ S T,
       (ellipticColumns E p b g S,ellipticColumns D p c g T) = (A*S,T)) :
    ∃ g : L ≃ₐ[K] L, ∀ S T, curveDoublePure D E p c b g (S,T) = (S,A*T) := by
  obtain ⟨g,hg⟩ := h
  refine ⟨g,?_⟩
  intro S T
  rw [curveDoublePure_apply]
  exact congrArg Prod.swap (hg T S)

end Q484.JointCrystal
