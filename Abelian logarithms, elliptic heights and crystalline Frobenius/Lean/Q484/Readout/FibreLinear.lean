import Q484.Readout.CharacterJet
import Q484.Readout.FibreCorrection

namespace Q484.Readout
open Q484.PositiveSection Q484.Arch MvPolynomial Matrix
noncomputable section

variable {J σ : Type} [Fintype J] {d : ℕ}

def fibreLinear (index : J → Fin d → σ) (L : J → (Fin d → ℂ) →ₗ[ℂ] ℂ) :
    MvPolynomial σ ℂ :=
  ∑ j, ∑ k, C (L j (Pi.single k 1)) * X (index j k)

theorem fibreLinear_degree (index : J → Fin d → σ) (L : J → (Fin d → ℂ) →ₗ[ℂ] ℂ) :
    (fibreLinear index L).totalDegree ≤ 1 := by
  unfold fibreLinear
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro j _
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro k _
  refine (totalDegree_mul _ _).trans ?_
  simp

theorem fibreLinear_eval (index : J → Fin d → σ) (L : J → (Fin d → ℂ) →ₗ[ℂ] ℂ)
    (z : σ → ℂ) :
    eval z (fibreLinear index L) = ∑ j, L j (fun k => z (index j k)) := by
  simp only [fibreLinear,map_sum,map_mul,eval_C,eval_X]
  exact Finset.sum_congr rfl fun j _ => characterDirection_sum (L j) (fun k => z (index j k))

theorem fibreLinear_bound (index : J → Fin d → σ) (L : J → (Fin d → ℂ) →ₗ[ℂ] ℂ)
    (z : σ → ℂ) {W : ℝ} (hz : ∀ j k, ‖z (index j k)‖ ≤ W) :
    ‖eval z (fibreLinear index L)‖ ≤ (∑ j, ∑ k, ‖L j (Pi.single k 1)‖) * W := by
  simp only [fibreLinear,map_sum,map_mul,eval_C,eval_X,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hz j k) (norm_nonneg _)

theorem fibreLinear_product {I V G : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup G]
    (e : (I → ℂ) ≃ₗ[ℂ] V) (exp : V →+ G)
    (ker : ∀ z : I → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (t : V ≃ₗ[ℂ] (I → ℂ)) (H : J → (I → ℂ) →ₗ[ℂ] ℂ) (m : J → I → ℤ)
    (hp : ∀ j y, H j (periodMatrix e t *ᵥ y) =
      2 * Real.pi * Complex.I * ∑ i, (m j i : ℂ) * y i)
    (index : J → Fin d → σ) (T : (Fin d → ℂ) →ₗ[ℂ] (I → ℂ))
    (z : σ → ℂ) (base : J → I → ℂ) (y : J → G)
    (hy : ∀ j, y j = exp (t.symm (base j)) + exp (t.symm (T (fun k => z (index j k))))) :
    (∏ j, character e exp (m j) (exp (t.symm (base j)))) *
      Complex.exp (eval z (fibreLinear index (fun j => (H j).comp T))) =
      ∏ j, character e exp (m j) (y j) := by
  rw [fibreLinear_eval, Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hy j]
  exact (fibre_value e exp ker t (H j) (m j) (hp j) _ _).symm

end
end Q484.Readout
