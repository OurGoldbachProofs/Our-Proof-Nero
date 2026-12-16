import Q484.Curve.SigmaSimpleProjection

namespace Q484.Curve
instance sigmaRingInvPair {K : Type*} [Field K] (e : K ≃+* K) :
    RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e

instance sigmaRingInvPairSymm {K : Type*} [Field K] (e : K ≃+* K) :
    RingHomInvPair e.symm.toRingHom e.toRingHom := RingHomInvPair.of_ringEquiv e.symm
open Module

theorem sigmaBlockDimension {F k σ : Type*} [Field F] [Field k] [Algebra k F]
    {n d : ℕ} [NeZero n] (a : σ → ℕ)
    (T : (Fin d → F) ≃ₗ[F] ((Σ s : σ, Fin n × Fin (a s)) → F))
    (τ : F ≃ₐ[k] F) (G : (Fin d → F) ≃ₛₗ[τ.toRingEquiv.toRingHom] (Fin d → F))
    (s t : σ) (h : ∀ x, simpleProjection a T t (G x) = 0 ↔ simpleProjection a T s x = 0) :
    a s = a t := by
  let q : (Fin d → F) →ₗ[F] Matrix (Fin n) (Fin (a t)) F := {
    toFun x := Matrix.of fun i j => τ.symm (simpleProjection a T t (G x) i j)
    map_add' := by
      intro x y
      ext i j
      change τ.symm (simpleProjection a T t (G (x+y)) i j) =
        τ.symm (simpleProjection a T t (G x) i j) + τ.symm (simpleProjection a T t (G y) i j)
      rw [map_add G,map_add (simpleProjection a T t),Matrix.add_apply,map_add]
    map_smul' := by
      intro c x
      ext i j
      simp only [Matrix.of_apply,map_smulₛₗ,map_smul,Matrix.smul_apply,smul_eq_mul,
        RingHom.id_apply,map_mul]
      change τ.symm (τ c) * _ = _
      rw [τ.symm_apply_apply] }
  have hk : LinearMap.ker q = LinearMap.ker (simpleProjection a T s) := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker,← h]
    constructor
    · intro hx
      ext i j
      apply τ.symm.injective
      rw [Matrix.zero_apply,map_zero]
      exact congrArg (fun M => M i j) hx
    · intro hx
      ext i j
      change τ.symm (simpleProjection a T t (G x) i j) = 0
      rw [hx,Matrix.zero_apply,map_zero]
  have hs : Function.Surjective q := by
    intro M
    obtain ⟨u,hu⟩ := simpleProjection_surjective a T t (Matrix.of fun i j => τ (M i j))
    obtain ⟨x,hx⟩ := G.surjective u
    refine ⟨x,?_⟩
    ext i j
    change τ.symm (simpleProjection a T t (G x) i j) = M i j
    rw [hx,hu,Matrix.of_apply,τ.symm_apply_apply]
  have he := q.finrank_range_add_finrank_ker.trans
    (simpleProjection a T s).finrank_range_add_finrank_ker.symm
  rw [hk,LinearMap.range_eq_top.mpr hs,LinearMap.range_eq_top.mpr
    (simpleProjection_surjective a T s),finrank_top,finrank_top] at he
  have dim := Nat.add_right_cancel he
  have hm (b : ℕ) : finrank F (Matrix (Fin n) (Fin b) F) = n * b := by
    change finrank F (Fin n → Fin b → F) = _
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_pi]
  have he' : n * a t = n * a s := (hm _).symm.trans (dim.trans (hm _))
  exact (Nat.eq_of_mul_eq_mul_left (NeZero.pos n) he').symm

end Q484.Curve
