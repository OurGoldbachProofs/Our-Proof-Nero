import Q484.Spectral.LastFactor
import Q484.Spectral.NetworkSaving

namespace Q484.Spectral
open Real
open scoped Classical
noncomputable section

variable {s d : ℕ} {C H : Type} [Fintype C] [Fintype H]

def lastProduct (A : Matrix C C ℂ) (B : Matrix H H ℂ)
    (y : ∀ i, lastDim C H (C × H) i) : ℂ :=
  A (y (.inl false)) (y (.inr ())).1 * B (y (.inl true)) (y (.inr ())).2

theorem lastWires_product :
    (lastWires : (∀ i, lastDim C H (C × H) i) → ℂ) =
      lastProduct (Matrix.of wireEnd) (Matrix.of wireEnd) := by
  funext y
  let c : C := y (.inl false)
  let h : H := y (.inl true)
  have he : y = lastPair c h ↔ c = (y (.inr ())).1 ∧ h = (y (.inr ())).2 := by
    constructor
    · intro e
      exact ⟨(congrArg Prod.fst (congrFun e (.inr ()))).symm,
        (congrArg Prod.snd (congrFun e (.inr ()))).symm⟩
    · rintro ⟨u,v⟩
      funext i
      rcases i with (_ | _) | ⟨⟩
      · rfl
      · rfl
      · exact Prod.ext u.symm v.symm
  unfold lastWires
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single h]
    · change (if y = lastPair c h then (1 : ℂ) else 0) =
        wireEnd c (y (.inr ())).1 * wireEnd h (y (.inr ())).2
      simp only [he, wireEnd]
      split_ifs <;> norm_num <;> tauto
    · intro j _ hj
      exact ite_eq_right (fun e => hj (congrFun e (.inl true)).symm)
    · simp
  · intro j _ hj
    exact Finset.sum_eq_zero fun t _ => ite_eq_right (fun e => hj (congrFun e (.inl false)).symm)
  · simp

set_option maxHeartbeats 1000000 in
theorem lastFactorCost (hs : 0 < s)
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (σ : ((∀ i, transferInput s d C H i) → ℂ) → ℝ)
    (τ : ((∀ i, lastDim C H (EndIndex s d) i) → ℂ) → ℝ)
    (ψ : ((∀ i, lastDim C H (C × H) i) → ℂ) → ℝ)
    (p : Matrix C C ℂ → ℝ) (q : Matrix H H ℂ → ℝ)
    (place : ∀ (A : ∀ i, Matrix (transferInput s d C H i)
        (incidenceBasis (lastPlace hs) (lastDim C H (EndIndex s d)) i) ℂ) V,
      σ (contractSites A (incidenceTensor (lastPlace hs) (lastDim C H (EndIndex s d)) V)) ≤ τ V)
    (mono : ∀ (A : ∀ i, Matrix (lastDim C H (EndIndex s d) i)
        (lastDim C H (C × H) i) ℂ) V, τ (contractSites A V) ≤ ψ V)
    (mul : ∀ A B, ψ (lastProduct A B) = p A * q B)
    (x : ℕ → ℝ) (U c h a : ℝ) (ha : 0 < a)
    (hl : 0 ≤ stationLength x (U^20)⁻¹ s s)
    (hp : p (Matrix.of wireEnd) ∈ Set.Icc 0
      (exp (stationProjection x s s * c * log 2 / a)))
    (hq : q (Matrix.of wireEnd) ∈ Set.Icc 0
      (exp (stationLength x (U^20)⁻¹ s s * h * log 2 / a))) :
    σ (chainFactor M R L (.inr true)) ≤ exp (edgeExpense s x U c h s * log 2 / a) := by
  rw [← lastFactorRestriction hs M R L]
  refine (place _ _).trans ((mono _ _).trans ?_)
  rw [lastWires_product, mul]
  refine (mul_le_mul hp.2 hq.2 hq.1 (exp_pos _).le).trans ?_
  rw [← exp_add, ← add_div, ← add_mul]
  apply exp_le_exp.mpr
  refine div_le_div_of_nonneg_right ?_ ha.le
  refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by norm_num))
  exact le_add_of_nonneg_right (mul_nonneg hl (by positivity))

end
end Q484.Spectral
