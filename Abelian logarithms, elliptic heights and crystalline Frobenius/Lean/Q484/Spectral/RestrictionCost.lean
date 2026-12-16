import Q484.Spectral.DirectSum
import Q484.Spectral.Selector

namespace Q484.Spectral
open Real
open scoped Classical

/-- Apply the ordinary spectral laws to two actual local restrictions.
The source bounds are on the wire products. Neither restricted summand
has to be nonzero. -/
theorem restrictionCost {S : Type*} [Fintype S]
    {d e f : S → Type*} [∀ i, Fintype (d i)] [∀ i, Fintype (e i)] [∀ i, Fintype (f i)]
    (A : ∀ i, Matrix (d i) (e i) ℂ) (B : ∀ i, Matrix (d i) (f i) ℂ)
    (V : (∀ i, e i) → ℂ) (W : (∀ i, f i) → ℂ)
    (φ : ((∀ i, d i) → ℂ) → ℝ) (ψ : ((∀ i, Bool × d i) → ℂ) → ℝ)
    (σ : ((∀ i, e i) → ℂ) → ℝ) (τ : ((∀ i, f i) → ℂ) → ℝ)
    (mono : ∀ (M : ∀ i, Matrix (d i) (Bool × d i) ℂ) T,
      φ (contractSites M T) ≤ ψ T)
    (add : ∀ T, ψ (blockTensor T) = ∑ j, φ (T j))
    (left : ∀ (M : ∀ i, Matrix (d i) (e i) ℂ) T, φ (contractSites M T) ≤ σ T)
    (right : ∀ (M : ∀ i, Matrix (d i) (f i) ℂ) T, φ (contractSites M T) ≤ τ T)
    (a U ℓ u c h : ℝ)
    (hU : 4 ≤ U) (hl : (U ^ 4)⁻¹ ≤ ℓ) (hu : u ≤ ℓ)
    (hd : ℓ - u ≤ 2 * (U ^ 20)⁻¹) (hc : c ≤ U)
    (ha : 0 < a) (hscale : a ≤ 2 * ℓ)
    (hm : σ V ≤ exp ((u*c+ℓ*h)*log 2/a))
    (hr : τ W ≤ exp ((ℓ*(1+c+h-500*(log U/log 2))+2*(U^20)⁻¹*c)*log 2/a)) :
    φ (contractSites A V + contractSites B W) ≤
      exp ((u*c+ℓ*h+ℓ*(U^100)⁻¹)*log 2/a) := by
  let T := fun b : Bool => if b then contractSites A V else contractSites B W
  have hs := spectral_sum_le T φ ψ mono add
  simp only [Fintype.sum_bool, T, ite_true, Bool.false_eq_true, ite_false] at hs
  have hb := hs.trans (add_le_add ((left A V).trans hm) ((right B W).trans hr))
  by_cases hp : 0 < φ (contractSites A V + contractSites B W)
  · have ht : 0 < log 2 := Real.log_pos (by norm_num)
    rw [← Real.log_le_log_iff hp (exp_pos _), Real.log_exp,
      le_div_iff₀ ha, ← div_le_iff₀ ht]
    apply selectorStep hU hl hu hd hc ha.le hscale le_rfl le_rfl _ _
    · intro _
      rw [div_mul_cancel₀ _ ht.ne', mul_div_cancel_right₀ _ ha.ne', Real.exp_log hp]
      exact hb
    · intro he
      exact (ha.ne' he).elim
  · exact (le_of_not_gt hp).trans (exp_pos _).le

end Q484.Spectral
