import Q484.Main.StageBudget

namespace Q484.Main
open Q484.Stopping Q484.Readout Filter

def stageSize (d n j : ℕ) : ℕ := n ^ (100 ^ (d-j))

noncomputable def stageError (d n j : ℕ) : ℝ :=
  ((2:ℝ)^((stageSize d n (j+1))^10))⁻¹

theorem stageSize_step {d j : ℕ} (n : ℕ) (hj : j < d) :
    stageSize d n j = (stageSize d n (j+1))^100 := by
  unfold stageSize
  rw [← pow_mul, ← pow_succ, show d-(j+1)+1 = d-j by omega]

theorem stageSize_ge (d n j : ℕ) (hn : 1 ≤ n) : n ≤ stageSize d n j := by
  simpa [stageSize] using Nat.pow_le_pow_right hn (show 1 ≤ 100^(d-j) from one_le_pow₀ (by decide))

theorem stageSize_anti (d n : ℕ) (hn : 1 ≤ n) : Antitone (stageSize d n) := by
  intro i j hij
  exact Nat.pow_le_pow_right hn (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hij d))

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The form heights can grow independently at each stage. The uniform
bound here is used only for the distance estimate, not for lattice heights. -/
theorem eventual_stage (k : ℕ) {τ : ℂ} (hτ : τ ≠ 0) (U : Matrix ι ι ℂ) (b : ι → ℂ)
    (d : ℕ) (hd : d = Fintype.card (Fin k → Letter ι)) :
    ∀ᶠ n : ℕ in atTop, ∀ H : ℕ → ℤ, (∀ i < d, H i ≤ (2:ℤ)^n) →
    let h := sample k τ U b
    let F := stageForms (symmetryForms (Letter ι) k) h H (stageError d n)
    ∃ j < d, equationSpace ℂ (F (j+1)) = equationSpace ℂ (F j) ∧
      equationSpace ℚ (F (j+1)) = equationSpace ℚ (F j) ∧
      Metric.infDist h (equationSpace ℂ (F j) : Set _) ≤
        ((2:ℝ)^((stageSize d n j)^5))⁻¹ ∧
      ∀ f : (Fin k → Letter ι) → ℤ, (∀ y, |f y| ≤ H j) →
        ‖integralForm ℂ f h‖ < stageError d n j →
        ∀ v ∈ equationSpace ℂ (F j), integralForm ℂ f v = 0 := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (pow_pos (norm_pos_iff.mpr hτ) k)
    (show (2:ℝ)⁻¹ < 1 by norm_num)
  rw [inv_pow] at hN
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 4, eventually_ge_atTop d,
    eventually_ge_atTop (d*d.factorial)] with n hn hn4 hnd hnf
  intro H hH
  have hn1 : 1 ≤ n := by omega
  have hge := fun j => stageSize_ge d n j hn1
  refine choose_stage k τ U b H (stageError d n)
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

end Q484.Main

