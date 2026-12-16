import Q484.Scales.Assembly
import Q484.Scales.Height
import Q484.Main.StageLattice
import Q484.Stopping.Complexify

namespace Q484.Main
open Q484.Stopping Q484.Scales Q484.Readout Filter Module
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem positive_rank (k : ℕ) {τ : ℂ} (hτ : τ ≠ 0) (U : Matrix ι ι ℂ) (v : ι → ℂ)
    {b d : ℕ} (hd : d = Fintype.card (Fin k → Letter ι)) (hb : 0 < b)
    (j : ℕ → ℕ) (hN : Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop) :
    let F := fun r => stageSystem k τ U v d (level b d) (cutoff b) r (j r)
    (∀ᶠ r in atTop, Metric.infDist (sample k τ U v) (equationSpace ℂ (F r) : Set _) ≤
      ((2:ℝ)^((stageSize d (level b d r) (j r))^5))⁻¹) →
    ∀ᶠ r in atTop, 0 < finrank ℤ (integralSolutions (F r)) ∧
      finrank ℤ (integralSolutions (F r)) ≤ d ∧
      ∃ m : ℕ, ∃ B : Module.Basis (Fin m) ℤ (integralSolutions (F r)),
        (∀ i y, |(B i : (Fin k → Letter ι) → ℤ) y| ≤ (2:ℤ)^Scales.count b r (j r)) ∧
        equationSpace ℚ (F r) = Submodule.span ℚ
          (Set.range fun i => fun y => ((B i : (Fin k → Letter ι) → ℤ) y : ℚ)) := by
  intro F hclose
  have hpos : 0 < ‖τ‖^k := pow_pos (norm_pos_iff.mpr hτ) _
  obtain ⟨N,hsmall⟩ := exists_pow_lt_of_lt_one hpos (show (2:ℝ)⁻¹ < 1 by norm_num)
  rw [inv_pow] at hsmall
  filter_upwards [hclose, hN.eventually (eventually_ge_atTop N),
    eventually_ge_atTop (d.factorial*d+d+1)] with r hc hn hr
  have hr1 : 1 ≤ r := by omega
  obtain ⟨u,m,hum,B,hB,hspan⟩ := stage_lattice k τ U v d hd (level b d)
    (cutoff b) r (j r) (2^prevBits b r (j r)) (by change 0 < 2^prevBits b r (j r); positivity)
      (fun _ hi => previous_cutoff hb hr1 hi)
  have heq : finrank ℤ (integralSolutions (F r)) = m := by
    rw [Module.finrank_eq_card_basis B, Fintype.card_fin]
  rw [heq]
  refine ⟨?_, by omega, m, B, ?_, hspan⟩
  · by_contra! hm
    have hbot : equationSpace ℚ (F r) = ⊥ := by
      apply bot_unique
      rw [show equationSpace ℚ (F r) = _ from hspan]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact False.elim (by have := i.isLt; omega)
    have hcomplex : equationSpace ℂ (F r) = ⊥ := by
      rw [equationSpace_complexify, hbot]
      apply bot_unique
      apply Submodule.span_le.mpr
      rintro _ ⟨z,hz,rfl⟩
      have hzero : z = 0 := by simpa using hz
      simp [hzero]
      rfl
    have hpow : N ≤ stageSize d (level b d r) (j r)^5 :=
      hn.trans (Nat.le_self_pow (by decide) _)
    have hinv := one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^N)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hpow)
    simp only [one_div] at hinv
    have hnear := hc.trans_lt ((hinv.trans_lt hsmall).trans_le (sample_first k τ U v))
    obtain ⟨z,hz,hz'⟩ := (Metric.infDist_lt_iff ⟨0,(equationSpace ℂ (F r)).zero_mem⟩).mp hnear
    rw [hcomplex] at hz
    have hzero : z = 0 := by simpa using hz
    rw [hzero,dist_zero_right] at hz'
    exact (lt_irrefl _) hz'
  · intro i y
    apply (hB i y).trans
    exact_mod_cast height_bound (j := j r) hb hr hum

end Q484.Main

