import Q484.JointCrystal.CurvePure
import Q484.JointCrystal.CurvePureAction
import Q484.JointCrystal.CurvePureReduce

namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine
attribute [local instance] primeFact

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]

theorem curvePureComposite (E D : WeierstrassCurve.Affine K)
    (b : ∀ p : Nat.Primes, killedBy p.val (Point (E.baseChange L)) ≃+
      (ZMod p.val × ZMod p.val))
    (c : ∀ p : Nat.Primes, killedBy p.val (Point (D.baseChange L)) ≃+
      (ZMod p.val × ZMod p.val))
    (r s : (L ≃ₐ[K] L) →* (∀ p : Nat.Primes, (Mat2 ℤ_[p.val])ˣ))
    (image : (IsOpen (Set.range r) ∧ ∀ g h, s g * s h = s h * s g) ∨
      ∃ t : (L ≃ₐ[K] L) →* (∀ p : Nat.Primes, sameDet ℤ_[p.val]),
        IsOpen (Set.range t) ∧ ∀ g p, (t g p).val = (r g p,s g p))
    (hr : ∀ p g, ∀ j : Fin 2,
      ellipticColumn E p (b p) g (if j = 0 then (1,0) else (0,1)) =
        ((glReduction p.val (r g p)).val 0 j,(glReduction p.val (r g p)).val 1 j))
    (hs : ∀ p g, ∀ j : Fin 2,
      ellipticColumn D p (c p) g (if j = 0 then (1,0) else (0,1)) =
        ((glReduction p.val (s g p)).val 0 j,(glReduction p.val (s g p)).val 1 j)) :
    ∀ᶠ p : Nat.Primes in Filter.cofinite, (2 : ZMod p.val) ≠ 0 →

      ∀ (N : ℕ) (h : p.val ∣ N)
        (u : killedBy N (Point (D.baseChange L)) ≃+ (ZMod N × ZMod N))
        (v : killedBy N (Point (E.baseChange L)) ≃+ (ZMod N × ZMod N)),
        pureCompatible h u (c p) → pureCompatible h v (b p) →
        ∀ A : Mat2 (ZMod p.val), A.det = 1 →
          letI := weierstrassAction D L
          letI := weierstrassAction E L
          ∃ g : L ≃ₐ[K] L, ∀ X : PureCopies (ZMod N),
            (doublePure N u v g X).1.map (ZMod.castHom h (ZMod p.val)) =
              X.1.map (ZMod.castHom h (ZMod p.val)) ∧
            (doublePure N u v g X).2.map (ZMod.castHom h (ZMod p.val)) =
              A * X.2.map (ZMod.castHom h (ZMod p.val)) := by
  filter_upwards [curvePure E D b c r s image hr hs] with p hp
  intro h2 N h u v hu hv A ha
  letI := weierstrassAction D L
  letI := weierstrassAction E L
  exact doublePure_reduce (Γ := L ≃ₐ[K] L) h u v (c p) (b p) hu hv A
    (curveDoublePure_lift D E p (c p) (b p) A (hp h2 A ha))

end Q484.JointCrystal
