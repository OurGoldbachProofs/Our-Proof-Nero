import Q484.Curve.SigmaRingBlocks
import Q484.Curve.SigmaTensorLift

namespace Q484.Curve
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open scoped TensorProduct Classical
set_option maxHeartbeats 1600000

variable {F D E σ k : Type*} [Field F] [CharZero F] [Field k] [Algebra k F]
    [Ring D] [Algebra ℚ D] [Ring E] [Algebra ℚ E]
    {n d : ℕ} [NeZero n] (a : σ → ℕ)
    (T : (Fin d → F) ≃ₗ[F] ((Σ s : σ, Fin n × Fin (a s)) → F))
    (ρ : E →+* Module.End F (Fin d → F)) (inc : D →ₐ[ℚ] E)
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F))
    (act : ∀ t s x, simpleProjection a T s (ρ (inc t) x) =
      W ((1 : F) ⊗ₜ[ℚ] t) s * simpleProjection a T s x)
    (τ : F ≃ₐ[k] F) (G : (Fin d → F) ≃ₛₗ[τ.toRingEquiv.toRingHom] (Fin d → F))
    (comm : ∀ t x, G (ρ (inc t) x) = ρ (inc t) (G x))

include act comm in
theorem sigmaGaloisBlocks (t : σ) :
    ∃ s : σ, a s = a t ∧ ∀ x, simpleProjection a T t (G x) = 0 ↔
      simpleProjection a T s x = 0 := by
  let e : F ≃ₐ[ℚ] F := AlgEquiv.ofRingEquiv (f := τ.toRingEquiv)
    (fun q => DFunLike.congr_fun
      (Subsingleton.elim (τ.toRingEquiv.toRingHom.comp (algebraMap ℚ F)) (algebraMap ℚ F)) q)
  let u : (F ⊗[ℚ] D) ≃ₐ[ℚ] (F ⊗[ℚ] D) :=
    Algebra.TensorProduct.congr e (AlgEquiv.refl : D ≃ₐ[ℚ] D)
  let f := (W.symm.toRingEquiv.trans u.toRingEquiv).trans W.toRingEquiv
  obtain ⟨s,hs⟩ := ringBlockPermutes f t
  change W (u (W.symm (Pi.single s 1))) = Pi.single t 1 at hs
  have lift := sigmaTensorLift a T ρ inc W act τ G comm u (fun _ _ => rfl)
  have hz (i : σ) (y x : Fin d → F)
      (h : ∀ j, simpleProjection a T j y = (Pi.single i 1 : σ → Matrix (Fin n) (Fin n) F) j *
        simpleProjection a T j x) : y = 0 ↔ simpleProjection a T i x = 0 := by
    constructor
    · rintro rfl
      simpa using (h i).symm
    · intro hx
      apply T.injective
      rw [map_zero]
      funext j
      obtain ⟨j,r,c⟩ := j
      have he : simpleProjection a T j y = 0 := by
        rw [h]
        by_cases hji : j = i
        · subst j; simp [hx]
        simp [Pi.single_apply,hji]
      exact congrArg (fun M => M r c) he
  have hk (x : Fin d → F) : simpleProjection a T t (G x) = 0 ↔ simpleProjection a T s x = 0 := by
    obtain ⟨y,hy,hgy⟩ := lift x (W.symm (Pi.single s 1))
    rw [W.apply_symm_apply] at hy
    rw [hs] at hgy
    rw [← hz t (G y) (G x) hgy,← hz s y x hy]
    exact map_eq_zero_iff G G.injective
  exact ⟨s,sigmaBlockDimension a T τ G s t hk,hk⟩

include act comm in
theorem sigmaGaloisBlocks_stable (P : ℕ → Prop) (x : Fin d → F)
    (hx : ∀ s, P (a s) → simpleProjection a T s x = 0) :
    ∀ t, P (a t) → simpleProjection a T t (G x) = 0 := by
  intro t ht
  obtain ⟨s,he,h⟩ := sigmaGaloisBlocks a T ρ inc W act τ G comm t
  exact (h x).mpr (hx s (he.symm ▸ ht))

end Q484.Curve
