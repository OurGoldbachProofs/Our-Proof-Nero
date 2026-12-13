import LebNearBase
import LebReflectCircle
import LebNearPhaseRot
open MeasureTheory Set
noncomputable section
namespace Leb
variable {n : ℕ}
private def kerJ (k : ℕ) (s : ℝ) := (s^(2*k) - s^(2*k+2))/2
private theorem jInt (k : ℕ) :
    (∫ s in (0:ℝ)..1, kerJ k s) = 1 / ((2*((k:ℝ)+1))^2-1) := by
  unfold kerJ
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub, integral_pow, integral_pow]
  · simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast
    have H : 0 < (2*((k:ℝ)+1))^2-1 := by nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    rw [eq_div_iff H.ne']
    field_simp
    ring
  · exact (continuous_id.pow _).intervalIntegrable _ _
  · exact (continuous_id.pow _).intervalIntegrable _ _

private theorem jkerPos (k : ℕ) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) : 0 ≤ kerJ k s := by
  unfold kerJ
  exact div_nonneg (sub_nonneg.mpr (pow_le_pow_of_le_one hs.1.le hs.2 (by omega))) (by norm_num)

private def termJ (c : ℕ → ℂ) (k : ℕ) (s : ℝ) := c k * (kerJ k s : ℂ)
private theorem integrableJ (c : ℕ → ℂ) (k : ℕ) :
    Integrable (termJ c k) (volume.restrict (Ioc 0 1)) := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
  apply Continuous.intervalIntegrable
  unfold termJ kerJ
  fun_prop

private theorem jNorm (c : ℕ → ℂ) (k : ℕ) :
    (∫ s in Ioc (0:ℝ) 1, ‖termJ c k s‖) = ‖c k‖ * (1 / ((2*((k:ℝ)+1))^2-1)) := by
  rw [← jInt, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  simp [termJ,abs_of_nonneg (jkerPos k hs)]

private theorem jSum (c : ℕ → ℂ) (hb : ∃ C : ℝ, ∀ k, ‖c k‖ ≤ C) :
    Summable (fun k => ∫ s in Ioc (0:ℝ) 1, ‖termJ c k s‖) := by
  obtain ⟨C,hC⟩ := hb
  have h : Summable (fun k : ℕ => C * (1 / ((k:ℝ)+1)^2)) := by
    apply Summable.mul_left
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide))
  apply Summable.of_nonneg_of_le _ _ h
  · intro k; exact integral_nonneg (fun _ => norm_nonneg _)
  · intro k
    rw [jNorm]
    have hden : ((k:ℝ)+1)^2 ≤ (2*((k:ℝ)+1))^2-1 := by nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    have hd : 0 < ((k:ℝ)+1)^2 := by positivity
    exact mul_le_mul (hC k) (one_div_le_one_div_of_le hd hden)
      (one_div_nonneg.mpr (hd.le.trans hden)) ((norm_nonneg _).trans (hC k))

private theorem jAE : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 1), s ∈ Ioo (0:ℝ) 1 := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

private theorem jAEeq (x : Fin n → ℝ) (t : ℝ) (c : ℕ → ℂ)
    (h : ∀ s : ℝ, |s| < 1 → HasSum (fun k => c k * (s:ℂ)^(2*k+2)) ((G x t s + G x t (-s))/2 - 1)) :
    (fun s => ∑' k, termJ c k s) =ᵐ[volume.restrict (Ioc (0:ℝ) 1)]
      (fun s => (1/2:ℂ) * ((((1-s^2)/s^2:ℝ):ℂ) * ((G x t s + G x t (-s))/2 - 1))) := by
  filter_upwards [jAE] with s hs
  rw [← (h s (by rw [abs_of_pos hs.1]; exact hs.2)).tsum_eq]
  rw [← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro k
  unfold termJ kerJ
  push_cast
  have nz : (s:ℂ) ≠ 0 := by exact_mod_cast hs.1.ne'
  rw [pow_add]
  field_simp

theorem nearJ_series (x : Fin n → ℝ) (t : ℝ) (c : ℕ → ℂ)
    (h : ∀ s : ℝ, |s| < 1 → HasSum (fun k => c k * (s:ℂ)^(2*k+2)) ((G x t s + G x t (-s))/2 - 1))
    (hb : ∃ C : ℝ, ∀ k, ‖c k‖ ≤ C) :
    HasSum (fun k => c k / (((2*((k:ℝ)+1))^2-1:ℝ):ℂ)) (J x t) := by
  have hi := hasSum_integral_of_summable_integral_norm (integrableJ c) (jSum c hb)
  rw [integral_congr_ae (jAEeq x t c h), integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one] at hi
  refine hi.congr_fun ?_
  intro k
  unfold termJ
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, jInt]
  push_cast
  ring


theorem nearJ_zero (x : Fin n → ℝ) (h : ∀ s : ℝ, |s| < 1 → G x 0 s = 1) :
    J x 0 = 0 := by
  unfold J
  rw [intervalIntegral.integral_of_le zero_le_one]
  apply mul_eq_zero_of_right
  apply integral_eq_zero_of_ae
  filter_upwards [jAE] with s hs
  have ht : |s| < 1 := by rw [abs_of_pos hs.1]; exact hs.2
  rw [h s ht,h (-s) (by rwa [abs_neg])]
  simp only [Pi.zero_apply]
  ring

theorem nearJ_nonpos (x : Fin n → ℝ) (t : ℝ) (h : ∀ s : ℝ, |s| < 1 → ‖G x t s‖ = 1) :
    (J x t).re ≤ 0 := by
  unfold J
  rw [← intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le zero_le_one]
  generalize hf : (fun s : ℝ => (1/2:ℂ) * ((((1-s^2)/s^2:ℝ):ℂ) * ((G x t s + G x t (-s))/2 - 1))) = f
  by_cases hi : Integrable f (volume.restrict (Ioc (0:ℝ) 1))
  · change RCLike.re (∫ s in Ioc (0:ℝ) 1, f s) ≤ (0:ℝ)
    rw [← integral_re hi]
    apply integral_nonpos_of_ae
    filter_upwards [jAE] with s hs
    have ht : |s| < 1 := by rw [abs_of_pos hs.1]; exact hs.2
    have ha := Complex.re_le_norm (G x t s)
    have hb := Complex.re_le_norm (G x t (-s))
    rw [h s ht] at ha
    rw [h (-s) (by rwa [abs_neg])] at hb
    change (f s).re ≤ 0
    rw [← hf]
    simp only [one_div,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.div_ofNat_re,Complex.sub_re,Complex.add_re,Complex.one_re]
    norm_num
    have hp : 0 ≤ (1-s^2)/s^2 := div_nonneg (by nlinarith [hs.1,hs.2]) (sq_nonneg _)
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (mul_nonpos_of_nonneg_of_nonpos hp (by linarith))
  · rw [integral_undef hi]; simp
#print axioms nearJ_series
#print axioms nearJ_zero
#print axioms nearJ_nonpos

theorem G_unit (x : Fin n → ℝ) (t s : ℝ) (hs : |s| < 1) : ‖G x t s‖ = 1 :=
  rot_unit (f := F x) (fun _ hz => F_ne x hz) (F_conj x) t s hs

theorem G_zero_t (x : Fin n → ℝ) (s : ℝ) (hs : |s| < 1) : G x 0 s = 1 :=
  rot_zero_t (f := F x) (fun _ hz => F_ne x hz) s hs

theorem J_zero (x : Fin n → ℝ) : J x 0 = 0 := nearJ_zero x (G_zero_t x)
theorem J_nonpos (x : Fin n → ℝ) (t : ℝ) : (J x t).re ≤ 0 := nearJ_nonpos x t (G_unit x t)

theorem nearJ_integrable (x : Fin n → ℝ) (t : ℝ) (c : ℕ → ℂ)
    (h : ∀ s : ℝ, |s| < 1 → HasSum (fun k => c k * (s:ℂ)^(2*k+2)) ((G x t s + G x t (-s))/2 - 1))
    (hb : ∃ C : ℝ, ∀ k, ‖c k‖ ≤ C) :
    IntervalIntegrable (fun s : ℝ => (((1-s^2)/s^2:ℝ):ℂ) * ((G x t s + G x t (-s))/2-1)) volume 0 1 := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have hn := hasSum_integral_of_summable_integral_norm (fun k => (integrableJ c k).norm)
    (by simpa using jSum c hb)
  by_cases z : ∀ k, c k = 0
  · have H := jAEeq x t c h
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    refine (integrable_zero _ _ μ).congr ?_
    filter_upwards [H] with s hs
    simp [termJ,z] at hs
    simp [hs]
  push Not at z
  obtain ⟨k,hk⟩ := z
  have hp := hn.tsum_eq
  have hg : Integrable (fun s => ∑' k, ‖termJ c k s‖) μ := by
    by_contra bad
    rw [integral_undef bad] at hp
    have pa : 0 < (2*((k:ℝ)+1))^2-1 := by nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    have pb : 0 < ∫ s in Ioc (0:ℝ) 1, ‖termJ c k s‖ := by
      rw [jNorm]
      exact mul_pos (norm_pos_iff.mpr hk) (by positivity)
    have H := hn.summable.tsum_pos (fun _ => integral_nonneg (fun _ => norm_nonneg _)) k pb
    exact H.ne' hp
  have hu : Integrable (fun s => ∑' k, termJ c k s) μ := by
    apply hg.mono' (Measurable.aestronglyMeasurable (Measurable.tsum (fun k => by unfold termJ kerJ; fun_prop)))
    filter_upwards [jAE] with s hs
    apply norm_tsum_le_tsum_norm
    obtain ⟨C,hC⟩ := hb
    have geo := summable_geometric_of_lt_one (sq_nonneg s) (show s^2 < 1 by nlinarith [hs.1, hs.2])
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (geo.mul_left C)
    intro i
    simp only [termJ,norm_mul,Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (jkerPos i ⟨hs.1,hs.2.le⟩)]
    rw [← pow_mul]
    apply mul_le_mul (hC i) _ (jkerPos i ⟨hs.1,hs.2.le⟩) ((norm_nonneg _).trans (hC i))
    unfold kerJ
    have := hs.1
    linarith [show 0 ≤ s^(2*i+2) by positivity, show 0 ≤ s^(2*i) by positivity]
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
  refine ((hu.congr (jAEeq x t c h)).const_mul (2:ℂ)).congr ?_
  filter_upwards with s
  ring
#print axioms nearJ_integrable
end Leb
