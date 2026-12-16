import Q484.Spectral.TailSelection
import Q484.Spectral.GramNorm

namespace Q484.Spectral
open Finset
noncomputable section

variable {Ω ι κ : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι] [Fintype κ]

private def sweepVector (V : Ω → Matrix ι κ ℂ) : EuclideanSpace ℂ (Ω × κ × ι) :=
  WithLp.toLp 2 fun p => V p.1 p.2.2 p.2.1

omit [Nonempty Ω] in
private theorem sweepVector_sq (V : Ω → Matrix ι κ ℂ) :
    ‖sweepVector V‖ ^ 2 = ∑ w, frobeniusSq (V w) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [sweepVector, Fintype.sum_prod_type, frobeniusSq]

omit [Fintype Ω] [Nonempty Ω] [Fintype ι] [Fintype κ] in
private theorem sweepVector_sum {I : Type*} (s : Finset I) (V : I → Ω → Matrix ι κ ℂ) :
    sweepVector (∑ i ∈ s, V i) = ∑ i ∈ s, sweepVector (V i) := by
  ext p
  simp [sweepVector, Finset.sum_apply, Matrix.sum_apply]

/-- The same randomization w is used across all error subsets. -/
def sweepTail {n : ℕ} (l : ℝ) (V : Finset (Fin n) → Ω → Matrix ι κ ℂ) :=
  ∑ j ∈ (range (n+1)).filter (fun j : ℕ => l * n < (j : ℝ)),
    ∑ e ∈ powersetCard j (univ : Finset (Fin n)), V e

theorem sweepSelection {n : ℕ} (ε l A : ℝ) (he : 0 ≤ ε)
    (V : Finset (Fin n) → Ω → Matrix ι κ ℂ)
    (moment : ∀ e, l * n < ((e : Finset (Fin n)).card : ℝ) →
      ∑ w, frobeniusSq (V e w) ≤ (Fintype.card Ω : ℝ) *
        ((2 : ℝ) ^ (A/2) * ε ^ e.card * (1+ε) ^ (n-e.card)) ^ 2) :
    ∃ w, ∀ i j, ‖sweepTail l V w i j‖ ≤
      (2 : ℝ) ^ (A/2) * ((2 : ℝ) ^ (-l) * (1+3*ε)) ^ n := by
  let B := (2 : ℝ) ^ (A/2) * ((2 : ℝ) ^ (-l) * (1+3*ε)) ^ n
  let D := Real.sqrt (Fintype.card Ω)
  have hd : 0 ≤ D := Real.sqrt_nonneg _
  have ds : D ^ 2 = (Fintype.card Ω : ℝ) := Real.sq_sqrt (by positivity)
  have bound : ‖sweepVector (sweepTail l V)‖ ≤ D * B := by
    unfold sweepTail
    rw [sweepVector_sum]
    apply (norm_sum_le _ _).trans
    unfold B
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (weighted_binomial_tail n ε l he)
        (by positivity : 0 ≤ (2 : ℝ) ^ (A/2))) hd)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [sweepVector_sum]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _e ∈ powersetCard j (univ : Finset (Fin n)),
          D * ((2 : ℝ) ^ (A/2) * ε ^ j * (1+ε) ^ (n-j)) := by
        refine Finset.sum_le_sum fun e hem => ?_
        have ec := (mem_powersetCard.mp hem).2
        have h := moment e (by rw [ec]; exact (mem_filter.mp hj).2)
        rw [ec] at h
        apply le_of_sq_le_sq _ (by positivity)
        rw [sweepVector_sq, mul_pow, ds]
        exact h
      _ = _ := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have total := pow_le_pow_left₀ (norm_nonneg _) bound 2
  rw [sweepVector_sq, mul_pow, ds] at total
  have fn (w : Ω) : 0 ≤ frobeniusSq (sweepTail l V w) := by
    unfold frobeniusSq
    positivity
  obtain ⟨w, hw⟩ := select_square_bound (fun w => Real.sqrt (frobeniusSq (sweepTail l V w)))
    (B := B) (by unfold B; positivity) (by simpa only [Real.sq_sqrt (fn _)] using total)
  refine ⟨w, fun i j => le_trans ?_ hw⟩
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (fn w)]
  unfold frobeniusSq
  exact (single_le_sum (f := fun i => ‖sweepTail l V w i j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans
      (single_le_sum (f := fun j => ∑ i, ‖sweepTail l V w i j‖ ^ 2)
        (fun _ _ => by positivity) (mem_univ j))

open Filter

/-- Every requested exponential rate holds for all sufficiently large R,
uniformly in N. A single choice handles every coordinate. -/
theorem sweepSelection_decay (ε l C K : ℝ) (he : 0 ≤ ε)
    (hr : (2 : ℝ) ^ (-l) * (1 + 3 * ε) < 1) :
    ∀ᶠ R : ℕ in atTop, ∀ (N : ℕ) (A : ℝ), A ≤ C * N →
      ∀ (V : Finset (Fin (R * N)) → Ω → Matrix ι κ ℂ),
      (∀ e, l * (R * N : ℕ) < ((e : Finset (Fin (R * N))).card : ℝ) →
        ∑ w, frobeniusSq (V e w) ≤ (Fintype.card Ω : ℝ) *
          ((2 : ℝ) ^ (A/2) * ε ^ e.card * (1+ε) ^ (R*N-e.card)) ^ 2) →
      ∃ w, ∀ i j, ‖sweepTail l V w i j‖ ≤ (2 : ℝ) ^ (-K * N) := by
  have hp : 0 ≤ (2 : ℝ) ^ (-l) * (1 + 3 * ε) := by positivity
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one hp hr).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < 2 ^ (-K - C / 2)))] with R hR
  intro N A hA V hV
  obtain ⟨w, hw⟩ := sweepSelection ε l A he V hV
  exact ⟨w, fun i j => (hw i j).trans (tail_rate_bound R N A C K _ hp hA (le_of_lt hR))⟩

end
end Q484.Spectral
