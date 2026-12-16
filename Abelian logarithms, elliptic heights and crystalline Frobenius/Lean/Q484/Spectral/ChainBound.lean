import Q484.Spectral.WeightedNetwork
import Q484.Spectral.FactorExpense
import Q484.Spectral.ScalarCost

namespace Q484.Spectral
open Real Polynomial
open scoped Classical

variable {s d t : ℕ} {C H : Type} [Fintype C] [Fintype H] [DecidableEq C] [DecidableEq H]

set_option maxHeartbeats 1200000 in
theorem chainBound
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (φ : SiteTensor s d t → ℝ)
    (χ : ExtendedTensor s d t → ℝ)
    (trivial : ∀ V, χ (extendTensor V) = φ V)
    (ψ : ((∀ i, Fin t × (Fin s ⊕ Bool) → transferInput s d C H i) → ℂ) → ℝ)
    (σ : (((i : ExtendedSites s) → transferInput s d C H i) → ℂ) → ℝ)
    (mono : ∀ (P : ∀ i, Matrix (extendedBasis s d t i)
      (Fin t × (Fin s ⊕ Bool) → transferInput s d C H i) ℂ) V,
      χ (contractSites P V) ≤ ψ V)
    (mult : ∀ V : Fin t × (Fin s ⊕ Bool) → ((∀ i, transferInput s d C H i) → ℂ),
      ψ (siteProduct (d := fun _ => transferInput s d C H) V) = ∏ j, σ (V j))
    (cost : ℕ → ℝ) (a w γ : ℝ) (ha : 0 < a)
    (hn : ∀ j, 0 ≤ σ (chainFactor M R L j))
    (first : σ (chainFactor M R L (.inr false)) ≤ 1)
    (last : σ (chainFactor M R L (.inr true)) ≤ exp (cost s * log 2 / a))
    (step : ∀ j : Fin s, σ (chainFactor M R L (.inl j)) ≤ exp (cost j.rev.val * log 2 / a))
    (saving : (t : ℝ) * ((∑ i : Fin (s+1), cost i.val) + γ / 2) ≤ w) :
    φ (chainOutput M R L) ≤ exp ((w - t * γ / 2) * log 2 / a) := by
  obtain ⟨P, hp⟩ := chainNetwork t M R L
  rw [← trivial, hp]
  have bound := mono P (siteProduct (d := fun _ => transferInput s d C H)
    (fun j : Fin t × (Fin s ⊕ Bool) => chainFactor M R L j.2))
  rw [mult] at bound
  have upper (j : Fin t × (Fin s ⊕ Bool)) :
      σ (chainFactor M R L j.2) ≤ exp (factorExpense s cost j.2 * log 2 / a) := by
    rcases j with ⟨_, j | b⟩
    · exact step j
    · cases b
      · simpa [factorExpense] using first
      · exact last
  refine bound.trans ((Finset.prod_le_prod₀ (fun j _ => hn j.2) (fun j _ => upper j)).trans ?_)
  rw [← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_mul]
  apply Real.exp_le_exp.mpr
  refine div_le_div_of_nonneg_right ?_ ha.le
  refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by norm_num))
  rw [Fintype.sum_prod_type]
  simp only [factorExpense_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [saving]

theorem signedChainBound (q : GaussianInt[X])
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) GaussianInt[X])
    (L : Matrix (EndIndex s d) (C × H) GaussianInt[X])
    (R : Matrix (C × H) (EndIndex s d) GaussianInt[X])
    (N l m r : ℕ) (z : ℂ) (hz : z ≠ 0) (b : Bool)
    (φ : SiteTensor s d t → ℝ)
    (scalar : ∀ (A : ∀ i, Matrix (siteBasis s d t i) (siteBasis s d t i) ℂ) V,
      φ (contractSites A V) ≤ φ V) (B : ℝ) :
    let f := if b then gaussianPlus else gaussianMinus
    φ (chainOutput (fun w i => (M w i).map (gaussianEval f m z))
      (R.map (gaussianEval f r z)) (L.map (gaussianEval f l z))) ≤ B →
    φ (signedEvaluation (weightedChain q M L R) N z b) ≤ B := by
  intro f bound
  rw [(weightedNetwork t q M L R N l m r z hz b).1]
  exact (spectral_smul_le _ _ φ scalar).trans bound

end Q484.Spectral
