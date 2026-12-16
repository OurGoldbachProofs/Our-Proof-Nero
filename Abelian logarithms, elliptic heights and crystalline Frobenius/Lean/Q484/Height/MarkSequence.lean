import Q484.Main.StageSequence
import Q484.Height.StageChoice

namespace Q484.Height
open Q484.Main Q484.Stopping Q484.Readout Filter

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem eventual_pure_stage (k : ℕ) (w : σ → ℂ) (a : σ) (ha : w a ≠ 0)
    (d : ℕ) (hd : d = Fintype.card (Fin k → σ)) :
    ∀ᶠ n : ℕ in atTop, ∀ H : ℕ → ℤ, (∀ i < d, H i ≤ (2:ℤ)^n) →
    let h := pureCoordinates k w
    let F := stageForms (symmetryForms (σ) k) h H (stageError d n)
    ∃ j < d, equationSpace ℂ (F (j+1)) = equationSpace ℂ (F j) ∧
      equationSpace ℚ (F (j+1)) = equationSpace ℚ (F j) ∧
      Metric.infDist h (equationSpace ℂ (F j) : Set _) ≤
        ((2:ℝ)^((stageSize d n j)^5))⁻¹ ∧
      (∀ i < j, H i ≤ ((2^((stageSize d n j)^4) : ℕ) : ℤ) ∧
        stageError d n i ≤ ((2:ℝ)^(2*(stageSize d n j)^5))⁻¹) ∧
      ∀ f : (Fin k → σ) → ℤ, (∀ y, |f y| ≤ H j) →
        ‖integralForm ℂ f h‖ < stageError d n j →
        ∀ v ∈ equationSpace ℂ (F j), integralForm ℂ f v = 0 := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (pow_pos (norm_pos_iff.mpr ha) k)
    (show (2:ℝ)⁻¹ < 1 by norm_num)
  rw [inv_pow] at hN
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 4, eventually_ge_atTop d,
    eventually_ge_atTop (d*d.factorial)] with n hn hn4 hnd hnf
  intro H hH
  have hn1 : 1 ≤ n := by omega
  have hge := fun j => stageSize_ge d n j hn1
  have prev (j : ℕ) (hj : j < d) (i : ℕ) (hi : i < j) :
      H i ≤ ((2^((stageSize d n j)^4) : ℕ) : ℤ) ∧
      stageError d n i ≤ ((2:ℝ)^(2*(stageSize d n j)^5))⁻¹ := by
    have h1 := hn1.trans (hge j)
    constructor
    · refine (hH i (hi.trans hj)).trans ?_
      push_cast
      apply pow_le_pow_right₀ (by norm_num)
      exact (hge j).trans (by simpa using Nat.pow_le_pow_right h1 (show 1 ≤ 4 by decide))
    · unfold stageError
      apply inv_anti₀ (by positivity)
      apply pow_le_pow_right₀ (by norm_num)
      have h5 : 2 ≤ (stageSize d n j)^5 := by
        exact (show 2 ≤ n by omega).trans ((hge j).trans (by
          simpa using Nat.pow_le_pow_right h1 (show 1 ≤ 5 by decide)))
      calc
        _ ≤ (stageSize d n j)^5 * (stageSize d n j)^5 := Nat.mul_le_mul_right _ h5
        _ = (stageSize d n j)^10 := (pow_add _ 5 5).symm
        _ ≤ _ := Nat.pow_le_pow_left (stageSize_anti d n hn1 (Nat.succ_le_of_lt hi)) _
  suffices hchoice :
    let h := pureCoordinates k w
    let F := stageForms (symmetryForms (σ) k) h H (stageError d n)
    ∃ j < d, equationSpace ℂ (F (j+1)) = equationSpace ℂ (F j) ∧
      equationSpace ℚ (F (j+1)) = equationSpace ℚ (F j) ∧
      Metric.infDist h (equationSpace ℂ (F j) : Set _) ≤
        ((2:ℝ)^((stageSize d n j)^5))⁻¹ ∧
      ∀ f : (Fin k → σ) → ℤ, (∀ y, |f y| ≤ H j) →
        ‖integralForm ℂ f h‖ < stageError d n j →
        ∀ v ∈ equationSpace ℂ (F j), integralForm ℂ f v = 0 by
    obtain ⟨j,hj,hc,hq,hdist,hstop⟩ := hchoice
    exact ⟨j,hj,hc,hq,hdist,prev j hj,hstop⟩
  refine pure_stage_choice k w a H (stageError d n)
    (fun j => ((2:ℝ)^((stageSize d n j)^10))⁻¹)
    (fun _ => 2^n) (stageSize d n) d hd (fun _ _ => one_le_pow₀ (by decide))
    ?_ (fun _ _ => by positivity) ?_ ?_ ?_
  · intro j hj i hi
    simpa using hH i (hi.trans_le hj)
  · intro j _ i hi
    apply inv_anti₀ (by positivity)
    apply pow_le_pow_right₀ (by norm_num)
    exact Nat.pow_le_pow_left (stageSize_anti d n hn1 (Nat.succ_le_of_lt hi)) _
  · intro j _
    have hR := Nat.pow_le_pow_right (n := 2) (by decide) (hge j)
    exact stage_budget _ _ _ (hnd.trans (hge j)) (hn4.trans (hge j))
      ((hnf.trans (Nat.lt_two_pow_self (n := n)).le).trans hR) hR
  · refine lt_of_le_of_lt ?_ hN
    apply inv_anti₀ (by positivity)
    apply pow_le_pow_right₀ (by norm_num)
    exact (hn.trans (hge d)).trans (by
      simpa using Nat.pow_le_pow_right (hn1.trans (hge d)) (show 1 ≤ 5 by decide))

end Q484.Height


