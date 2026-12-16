import Q484.Tensor.Joint
import Q484.Local.EnvelopeIdeal

namespace Q484.Criterion
open NumberField MvPolynomial

variable {F V I W Ξ : Type} [Field F] [NumberField F]

theorem factorCoeffBound (P : W → Ξ → Matrix I I (MvPolynomial V F))
    (b : InfinitePlace F → ℝ) (B : ℝ)
    (hinf : ∀ (l : InfinitePlace F) w u i j e,
      ‖l.embedding ((P w u i j).coeff e)‖ ≤ b l)
    (hmax : ∀ l, b l ≤ B) (τ : F →ₐ[ℚ] ℂ) (w : W) (u : Ξ) (i j : I) (e : V →₀ ℕ) :
    ‖τ ((P w u i j).coeff e)‖ ≤ B := by
  have h := hinf (InfinitePlace.mk τ.toRingHom) w u i j e
  rw [InfinitePlace.norm_embedding_eq] at h
  exact h.trans (hmax _)

theorem factorMass [Fintype V] (P : W → Ξ → Matrix I I (MvPolynomial V F))
    (degree : ℕ) (hd : ∀ w u i j, (P w u i j).totalDegree ≤ degree)
    (b : InfinitePlace F → ℝ) (B : ℝ)
    (hinf : ∀ (l : InfinitePlace F) w u i j e,
      ‖l.embedding ((P w u i j).coeff e)‖ ≤ b l)
    (hmax : ∀ l, b l ≤ B) (τ : F →+* ℂ) (w : W) (u : Ξ) (i j : I) :
    (∑ e ∈ (P w u i j).support, ‖τ ((P w u i j).coeff e)‖) ≤
      ((degree : ℝ) + 1)^Fintype.card V * B := by
  classical
  have hb (e : V →₀ ℕ) : ‖τ ((P w u i j).coeff e)‖ ≤ B :=
    factorCoeffBound P b B hinf hmax τ.toRatAlgHom w u i j e
  have hc : ((P w u i j).support.card : ℝ) ≤ ((degree : ℝ) + 1)^Fintype.card V := by
    exact_mod_cast Q484.Tensor.joint_support_card (P w u i j) (hd w u i j)
  refine (Finset.sum_le_sum (s := (P w u i j).support) (fun e _ => hb e)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc ((norm_nonneg _).trans (hb 0))

end Q484.Criterion
