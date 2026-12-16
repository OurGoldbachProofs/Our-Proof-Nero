import Q484.Spectral.GroupedLaurent
import Q484.Spectral.NetworkProduct

namespace Q484.Spectral
set_option maxHeartbeats 800000
open Real
open scoped Classical

/-- Apply the same cost bounds independently to all tensor copies.
The local matrices may couple the copies arbitrarily within a station. -/
theorem networkLaurentCost {s d t : ℕ} {I : Type} [Fintype I]
    (support : ChainEntries s d t → Finset ℤ) (c : ChainEntries s d t → ℤ → ℤ)
    (z : ℂ) (D : Fin t × I → ChainSites s → Type) [∀ j i, Fintype (D j i)]
    (A : ∀ i, Matrix (siteBasis s d t i) (∀ j, D j i) ℂ)
    (T : ∀ j, ((i : ChainSites s) → D j i) → ℂ)
    (eval : siteEvaluation support c z = contractSites A (siteProduct T))
    (φ : SiteTensor s d t → ℝ)
    (ψ : ((∀ i, ∀ j, D j i) → ℂ) → ℝ)
    (σ : ∀ j, (((i : ChainSites s) → D j i) → ℂ) → ℝ)
    (mono : ∀ (M : ∀ i, Matrix (siteBasis s d t i) (∀ j, D j i) ℂ) V,
      φ (contractSites M V) ≤ ψ V)
    (mult : ∀ V, ψ (siteProduct V) = ∏ j, σ j (V j))
    (cost : I → ℝ) (a w γ : ℝ) (ha : 0 < a)
    (hn : ∀ j, 0 ≤ σ j (T j))
    (hc : ∀ j, σ j (T j) ≤ exp (cost j.2 * log 2 / a))
    (saving : (t : ℝ) * ((∑ i, cost i) + γ / 2) ≤ w) :
    φ (siteEvaluation support c z) ≤ exp ((w - t * γ / 2) * log 2 / a) := by
  rw [eval]
  have hnet := mono A (siteProduct T)
  rw [mult] at hnet
  refine hnet.trans ((Finset.prod_le_prod₀ (fun j _ => hn j) (fun j _ => hc j)).trans ?_)

  rw [← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_mul]
  apply Real.exp_le_exp.mpr
  refine div_le_div_of_nonneg_right ?_ ha.le
  refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num))
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [saving]

end Q484.Spectral
