import Q484.Tensor.ProbeOriginalSelector
import Q484.Tensor.ProbeBlock
import Q484.Tensor.ProbeBlockCost

namespace Q484.Tensor
open Q484.Spectral Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {S K : Type} [Fintype S] [Fintype K]

theorem probeAugmentedSelector (I : Set S) [Fintype ↥I]
    (P : OrdinarySystem S) (Q : OrdinarySystem ↥I)
    (D : S → Type) [∀ s, Fintype (D s)] (h : ∀ s, s ∉ I → Unique (D s))
    (V : K → Fin 3 → (∀ s, D s) → ℂ)
    (p : Fin 3 → Fin (Fintype.card K + 1))
    (a t L M A : ℝ) (ht : 0 ≤ t) (htL : t ≤ L)
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hw : (sweepLocalWords K p).Nonempty)
    (support : ∀ (B : ↥I → Type) [∀ i, Fintype (B i)] (U : (∀ i, B i) → ℂ),
      a * (log (P.placed (fun i : ↥I => i.val) B U) / log 2) =
        t * (log (Q.value B U) / log 2))
    (single : ∀ k j, V k j ≠ 0 →
      a * (log (P.value D (V k j)) / log 2) ≤ if j = 0 then M else A)
    (B F : S → Type) [∀ s, Fintype (B s)] [∀ s, Fintype (F s)]
    (e : ∀ s, F s ≃ D s × B s)
    (T : (∀ s, B s) → ℂ) (hT : T ≠ 0)
    (U : K → Fin 3 → (∀ s, F s) → ℂ)
    (hU : ∀ i j x, U i j x = V i j (fun s => (e s (x s)).1) * T (fun s => (e s (x s)).2))
    (H : ℝ) (hH : 0 ≤ H) (hcost : a * (log (P.value B T) / log 2) ≤ 3*H) :
    a * (log (P.value (fun s => K → F s)
      (∑ w ∈ sweepLocalWords K p, sweepCellTensor F U w)) / log 2) ≤
      ((p 0).val : ℝ) * M + ((p 1).val + (p 2).val : ℝ) * A +
        L * (log ((sweepLocalWords K p).card : ℝ) / log 2) +
        3 * (Fintype.card K : ℝ) * H := by
  by_cases hn : ∑ w ∈ sweepLocalWords K p, sweepCellTensor F U w = 0
  · rw [hn,P.zero,Real.log_zero,zero_div,mul_zero]
    have hl := ht.trans htL
    have hw' : 1 ≤ ((sweepLocalWords K p).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hw
    have hlog := Real.log_nonneg hw'
    have h₂ := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    positivity
  let E := fun s => (Equiv.arrowCongr (Equiv.refl K) (e s)).trans (probeBlockEquiv K D B s)
  have he (x : ∀ s, K → F s) :
      (∑ w ∈ sweepLocalWords K p, sweepCellTensor F U w) x =
      (∑ w ∈ sweepLocalWords K p, sweepCellTensor D V w) (fun s => (E s (x s)).1) *
        Q484.Criterion.sitePower (Fintype.card K) T (fun s => (E s (x s)).2) := by
    refine Eq.trans ?_ (probeBlock D B V T p (fun s i => e s (x s i)))
    rw [Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold sweepCellTensor siteProduct
    exact Finset.prod_congr rfl fun i _ => hU i (w i) (fun s => x s i)
  rw [probeBlockCost P (fun s => K → D s) B (fun s => K → F s) (Fintype.card K) E _ T _ he hn hT a]
  refine add_le_add (probeOriginalSelector I P Q D h V p a t L M A ht htL hM hA hw support single) ?_
  linarith only [mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg (α := ℝ) (Fintype.card K))]

end
end Q484.Tensor

