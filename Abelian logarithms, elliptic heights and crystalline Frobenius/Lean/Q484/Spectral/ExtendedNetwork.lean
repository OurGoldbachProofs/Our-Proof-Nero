import Q484.Spectral.GroupedLaurent
import Q484.Spectral.NetworkProduct

namespace Q484.Spectral
set_option maxHeartbeats 800000
open Real
open scoped Classical

abbrev ExtendedSites (s : ℕ) := ChainSites s ⊕ Fin s

def extendedBasis (s d t : ℕ) : ExtendedSites s → Type
  | .inl i => siteBasis s d t i
  | .inr _ => Unit

abbrev ExtendedTensor (s d t : ℕ) := ((i : ExtendedSites s) → extendedBasis s d t i) → ℂ

def extendTensor {s d t : ℕ} (V : SiteTensor s d t) : ExtendedTensor s d t :=
  fun x => V (fun i => x (.inl i))

/-- Horizontal projections are auxiliary sites with one-dimensional output. -/
theorem extendedNetworkCost {s d t : ℕ} {I : Type} [Fintype I]
    (Y : SiteTensor s d t)
    (D : Fin t × I → ExtendedSites s → Type) [∀ j i, Fintype (D j i)]
    (A : ∀ i, Matrix (extendedBasis s d t i) (∀ j, D j i) ℂ)
    (T : ∀ j, ((i : ExtendedSites s) → D j i) → ℂ)
    (eval : extendTensor Y = contractSites A (siteProduct T))
    (φ : SiteTensor s d t → ℝ)
    (χ : ExtendedTensor s d t → ℝ)
    (trivial : ∀ V, χ (extendTensor V) = φ V)
    (ψ : ((∀ i, ∀ j, D j i) → ℂ) → ℝ)
    (σ : ∀ j, (((i : ExtendedSites s) → D j i) → ℂ) → ℝ)
    (mono : ∀ (M : ∀ i, Matrix (extendedBasis s d t i) (∀ j, D j i) ℂ) V,
      χ (contractSites M V) ≤ ψ V)
    (mult : ∀ V, ψ (siteProduct V) = ∏ j, σ j (V j))
    (cost : I → ℝ) (a w γ : ℝ) (ha : 0 < a)
    (hn : ∀ j, 0 ≤ σ j (T j))
    (hc : ∀ j, σ j (T j) ≤ exp (cost j.2 * log 2 / a))
    (saving : (t : ℝ) * ((∑ i, cost i) + γ / 2) ≤ w) :
    φ Y ≤ exp ((w - t * γ / 2) * log 2 / a) := by
  rw [← trivial, eval]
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
