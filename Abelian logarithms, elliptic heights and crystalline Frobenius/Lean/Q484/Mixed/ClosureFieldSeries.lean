import Q484.Mixed.SeriesClosure
import Q484.Mixed.ClosureField
namespace Q484.Mixed
open MvPolynomial
variable {K F V : Type} [Field K] [Field F]
variable {M : Type} [NormedField M] [Algebra K F] [Algebra K M]

theorem closureField_eval (σ : F →ₐ[K] M) (x : V → closureField σ)
    (P : MvPolynomial V F) :
    (closureField σ).val (eval x (MvPolynomial.map (closureFieldMap σ).toRingHom P)) =
      eval (fun i => (x i : M)) (MvPolynomial.map σ.toRingHom P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.map_C, eval_C]
    rfl
  | add P Q hp hq => simp only [map_add, hp, hq]
  | mul_X P i hp =>
    simp only [map_mul, MvPolynomial.map_X, eval_X, hp]
    rfl

theorem closureField_series (σ : F →ₐ[K] M) (x : V → M)
    (hx : ∀ i, x i ∈ closureField σ) (P : ℕ → MvPolynomial V F) {z : M}
    (hs : HasSum (fun h => eval x (MvPolynomial.map σ.toRingHom (P h))) z) :
    ∃ u : closureField σ, (u : M) = z ∧
      HasSum (fun h => eval (fun i => (⟨x i, hx i⟩ : closureField σ))
        (MvPolynomial.map (closureFieldMap σ).toRingHom (P h))) u := by
  have hz : z ∈ closureField σ :=
    series_mem (closureField σ).toSubfield
      (show IsClosed (closureField σ : Set M) by rw [closureField_carrier]; exact isClosed_closure)
      σ (fun b => (closureFieldMap σ b).property) x hx P hs
  refine ⟨⟨z, hz⟩, rfl, ?_⟩
  unfold HasSum at hs ⊢
  apply (closureField_isometry σ).isEmbedding.isInducing.tendsto_nhds_iff.mpr
  simp only [Function.comp_def, map_sum, closureField_eval]
  exact hs

end Q484.Mixed

