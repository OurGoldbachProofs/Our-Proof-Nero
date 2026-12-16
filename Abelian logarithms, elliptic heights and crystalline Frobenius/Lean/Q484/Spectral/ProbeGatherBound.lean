import Q484.Tensor.ProbeImage
import Q484.Spectral.OrdinaryEnvelope

namespace Q484.Spectral
open Real Finset
open scoped Classical

private theorem gatherLogNonneg (n : ℕ) : 0 ≤ log (n : ℝ) / log 2 := by
  by_cases h : n = 0
  · simp [h]
  exact div_nonneg (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))
    (log_pos (by norm_num : (1 : ℝ) < 2)).le

variable {S : Type} [Fintype S] (f : Q484.Tensor.ProbeImage) (p : S → ℝ × ℝ)
  (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ)

theorem probeGatherBound (o : ℝ × ℝ) (hV : V ≠ 0)
    (hconst : f.cost S (fun _ => o) D V = 0) :
    f.cost S p D V ≤ ∑ i, cartesianLength o (p i) * (log (Fintype.card (D i)) / log 2) := by
  simpa only [hconst, zero_add] using f.move S (fun _ => o) p D V hV

theorem probeGatherBoundAll (o : ℝ × ℝ) (hzero : f.cost S p D 0 = 0)
    (hconst : V ≠ 0 → f.cost S (fun _ => o) D V = 0) :
    f.cost S p D V ≤ ∑ i, cartesianLength o (p i) * (log (Fintype.card (D i)) / log 2) := by
  by_cases hV : V = 0
  · rw [hV, hzero]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (gatherLogNonneg _)
  exact probeGatherBound f p D V o hV (hconst hV)

variable [DecidableEq S]

theorem probeGatherDiameter (j : S) (hV : V ≠ 0)
    (hconst : f.cost S (fun _ => p j) D V = 0) :
    f.cost S p D V ≤ siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2) := by
  have hp (i : S) (_ : i ∈ univ) : (Fintype.card (D i) : ℝ) ≠ 0 := by
    have hi : Nonempty (D i) := by
      by_contra h
      exact hV (funext fun y => (h ⟨y i⟩).elim)
    exact_mod_cast Fintype.card_ne_zero
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod hp, Finset.sum_div, Finset.mul_sum]
  exact (probeGatherBound f p D V (p j) hV hconst).trans
    (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (length_le_siteDiameter p j i) (gatherLogNonneg _))

theorem probeGatherDiameterAll (j : S) (hzero : f.cost S p D 0 = 0)
    (hconst : V ≠ 0 → f.cost S (fun _ => p j) D V = 0) :
    f.cost S p D V ≤ siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2) := by
  by_cases hV : V = 0
  · rw [hV, hzero]
    have hd : 0 ≤ siteDiameter p :=
      le_trans (Real.sqrt_nonneg _) (length_le_siteDiameter p j j)
    exact mul_nonneg hd (gatherLogNonneg _)
  exact probeGatherDiameter f p D V j hV (hconst hV)

end Q484.Spectral
