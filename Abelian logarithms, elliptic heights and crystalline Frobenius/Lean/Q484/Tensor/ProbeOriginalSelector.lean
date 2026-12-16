import Q484.Tensor.ProbeTrimBlock
import Q484.Spectral.SweepCells

namespace Q484.Tensor
open Q484.Spectral Real
open scoped Classical
noncomputable section

variable {S K : Type} [Fintype S] [Fintype K] [DecidableEq K]

theorem probeOriginalSelector (I : Set S) [Fintype ↥I]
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
      a * (log (P.value D (V k j)) / log 2) ≤ if j = 0 then M else A) :
    a * (log (P.value (fun s => K → D s)
      (∑ w ∈ sweepLocalWords K p, sweepCellTensor D V w)) / log 2) ≤
      ((p 0).val : ℝ) * M + ((p 1).val + (p 2).val : ℝ) * A +
        L * (log ((sweepLocalWords K p).card : ℝ) / log 2) := by
  let V' := fun k j (x : ∀ i : ↥I, D i.val) => V k j (probeExt I D h x)
  let D' := fun i : ↥I => D i.val
  have hs (k : K) (j : Fin 3) (hn : V' k j ≠ 0) :
      t * (log (Q.value D' (V' k j)) / log 2) ≤ if j = 0 then M else A := by
    have hn' : V k j ≠ 0 := by
      intro he
      apply hn
      funext x
      exact congrFun he (probeExt I D h x)
    have hv := single k j hn'
    rw [probe_trim I D h P (V k j), support] at hv
    exact hv
  rw [probe_trim I (fun s => K → D s) (probeBlockUnique I D h K) P _, support]
  have he : (fun x => (∑ w ∈ sweepLocalWords K p, sweepCellTensor D V w)
      (probeExt I (fun s => K → D s) (probeBlockUnique I D h K) x)) =
      ∑ w ∈ sweepLocalWords K p, sweepCellTensor D' V' w :=
    funext (probeTrimBlock I D h V (sweepLocalWords K p))
  rw [he]
  by_cases hn : ∑ w ∈ sweepLocalWords K p, sweepCellTensor D' V' w = 0
  · rw [hn, Q.zero, Real.log_zero, zero_div, mul_zero]
    have hl := ht.trans htL
    have hw' : 1 ≤ ((sweepLocalWords K p).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hw
    have hlog := Real.log_nonneg hw'
    have h₂ := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    positivity
  exact sweepCellSelector Q D' V' _ p t L M A ht htL (fun _ hx => (Finset.mem_filter.mp hx).2) hs hn

end
end Q484.Tensor
