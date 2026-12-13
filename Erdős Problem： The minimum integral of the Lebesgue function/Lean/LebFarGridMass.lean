import LebFarGridKernel
import LebFarGridQuadReal
import LebRecipFirstAnalytic
import LebRecipBasic
open Real MeasureTheory
namespace Leb
theorem grid_mass {n : ℕ} (hn : 10 ≤ n) (θ : ℝ) :
    Continuous (fun s => poisson (r n) (θ-s)) ∧
    (∀ s, 0 ≤ poisson (r n) (θ-s)) ∧
    ((∑ j : Fin n × Bool, poisson (r n) (θ-phi (zeros n) j))/n ≤ 10) ∧
    (∫ s in -π..π, poisson (r n) (θ-s)) ≤ 10 := by
  have hn' : (10:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hr : 0 < r n := Real.exp_pos _
  have lt : r n < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr
    (div_pos (mul_pos (by norm_num) (Real.log_pos (by linarith))) hp))
  have hc : Continuous (fun s : ℝ => poisson (r n) (θ-s)) := (continuous_poisson hr lt).comp (continuous_const.sub continuous_id : Continuous (fun s : ℝ => θ - s))
  have norm : (∫ s in -π..π, poisson (r n) (θ-s)) = 2*π := by
    apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal]
    simpa [poisson] using poisson_eval hr lt θ 1
  refine ⟨hc,fun _ => poisson_nonneg hr lt _,?_,by linarith [pi_lt_four]⟩
  obtain ⟨α,inst,k,c,hk,err⟩ := grid_kernel hn θ
  let f (s : ℝ) := ∑ i, c i * Complex.exp ((k i:ℂ)*s*Complex.I)
  obtain ⟨cf,quad,_⟩ := grid_quad_real (n := n) (by omega) k c
    (fun i => by have := hk i; omega) f (fun _ => rfl)
  have bound (s : ℝ) : |(f s).re - poisson (r n) (θ-s)| ≤ 1 := by
    have a := (Complex.abs_re_le_norm (f s - (poisson (r n) (θ-s):ℂ))).trans (err s)
    rw [Complex.sub_re,Complex.ofReal_re] at a
    exact a.trans ((div_le_iff₀ hp).mpr (by linarith))
  have le : (∫ s in -π..π, (f s).re) ≤ (∫ s in -π..π, (poisson (r n) (θ-s) + 1)) := by
    apply intervalIntegral.integral_mono_on (by linarith [pi_pos])
      (cf.intervalIntegrable _ _) ((hc.add continuous_const).intervalIntegrable _ _)
    intro s _
    change (f s).re ≤ poisson (r n) (θ-s) + 1
    linarith [(abs_le.mp (bound s)).2]
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    intervalIntegrable_const, norm, intervalIntegral.integral_const, smul_eq_mul] at le
  have b : (∑ j : Fin n × Bool, (f (phi (zeros n) j)).re) / n ≤ 4 := by
    rw [quad,one_div,inv_mul_le_iff₀ pi_pos]
    linarith
  rw [div_le_iff₀ hp] at b ⊢
  calc
    _ ≤ ∑ j : Fin n × Bool, ((f (phi (zeros n) j)).re + 1) := by
      exact Finset.sum_le_sum fun j _ => by linarith [(abs_le.mp (bound (phi (zeros n) j))).1]
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
        Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul]
      push_cast
      linarith
#print axioms grid_mass
end Leb
