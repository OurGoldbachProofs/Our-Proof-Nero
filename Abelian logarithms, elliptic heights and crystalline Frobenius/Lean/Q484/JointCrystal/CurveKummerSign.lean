import Q484.Height.WeierstrassPure

namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine
attribute [local instance] primeFact
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
  (E E₀ : WeierstrassCurve.Affine K) (p : Nat.Primes)

private theorem column_eval
    (b : killedBy p.val (Point (E.baseChange L)) ≃+ (ZMod p.val × ZMod p.val))
    (g : L ≃ₐ[K] L) (z : killedBy p.val (Point (E.baseChange L))) :
    letI := weierstrassAction E L
    let S : Matrix (Fin 2) (Fin 2) (ZMod p.val) := !![(b z).1,0;(b z).2,0]
    b (torsionTranslate p.val g z) =
      (ellipticColumns E p b g S 0 0, ellipticColumns E p b g S 1 0) := by
  letI := weierstrassAction E L
  change b (torsionTranslate p.val g z) = b (torsionTranslate p.val g (b.symm (b z)))
  rw [b.symm_apply_apply]

theorem curveKummer_sign
    (b : killedBy p.val (Point (E.baseChange L)) ≃+ (ZMod p.val × ZMod p.val))
    (c : killedBy p.val (Point (E₀.baseChange L)) ≃+ (ZMod p.val × ZMod p.val))
    (lift : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod p.val), A.det = 1 →
      ∃ g : L ≃ₐ[K] L, ∀ S T,
        (ellipticColumns E p b g S, ellipticColumns E₀ p c g T) = (A * S,T)) :
    ∃ s : L ≃ₐ[K] L, s ∈ weierstrassKernel E₀ L p.val ∧
      (letI := weierstrassAction E L
       ∀ z : killedBy p.val (Point (E.baseChange L)), s • z.val = -z.val) := by
  obtain ⟨s,hs⟩ := lift (-1) (by simp [Matrix.det_fin_two])
  refine ⟨s,?_,?_⟩
  · letI := weierstrassAction E₀ L
    intro z
    have h := column_eval E₀ p c s z
    dsimp only at h
    have e := fun T => congrArg Prod.snd (hs 0 T)
    dsimp only at e
    rw [e] at h
    exact congrArg Subtype.val (c.injective h)
  · letI := weierstrassAction E L
    intro z
    have h := column_eval E p b s z
    dsimp only at h
    have e := fun S => congrArg Prod.fst (hs S 0)
    dsimp only at e
    rw [e, neg_mul, one_mul] at h
    have d : b (torsionTranslate p.val s z) = b (-z) := by
      rw [map_neg]
      exact h
    exact congrArg Subtype.val (b.injective d)

end Q484.JointCrystal
