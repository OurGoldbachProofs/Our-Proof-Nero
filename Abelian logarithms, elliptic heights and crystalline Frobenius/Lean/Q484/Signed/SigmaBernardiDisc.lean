import Q484.Signed.SigmaRadius
import Q484.Signed.SigmaProduct
import Q484.Signed.SigmaBernardiEven

namespace Q484.Signed
open PowerSeries Filter Topology

variable {K : Type*} [NormedField K] [CharZero K] [CompleteSpace K]

theorem bernardi_disc {f : PowerSeries K} (hf : sigmaEven f)
    {C₀ D : ℝ} (hc : 0 < C₀) (hd : 0 < D)
    (bound : ∀ n, ‖coeff n (subst (bernardiPrimitive (bernardiPrimitive (-f)))
      (PowerSeries.exp K))‖ ≤ C₀ * D ^ n) :
    ∀ᶠ x : K in 𝓝 0, x ≠ 0 → ∃ S, SeriesValue x (bernardiSeries f) S ∧
      ‖S - x‖ < ‖x‖ := by
  obtain ⟨g,hg,_,hg0⟩ := bernardi_series_factor hf
  let a := fun n => coeff n (bernardiSeries f)
  have ha0 : a 0 = 0 := by simp [a,hg,coeff_zero_eq_constantCoeff]
  have ha1 : a 1 = 1 := by
    change coeff (0 + 1) (bernardiSeries f) = 1
    rw [hg, coeff_succ_X_mul, coeff_zero_eq_constantCoeff, hg0]
  have ha : ∀ n, ‖a n‖ ≤ (C₀ / D) * D ^ n := by
    intro n
    cases n with
    | zero => rw [ha0, norm_zero]; positivity
    | succ n =>
      change ‖coeff (n+1) (bernardiSeries f)‖ ≤ _
      rw [bernardiSeries,coeff_succ_X_mul,pow_succ,← mul_assoc,mul_right_comm,
        div_mul_cancel₀ _ hd.ne']
      exact bound n
  obtain ⟨r,hr,hradius⟩ := sigma_linear_radius hd (div_pos hc hd) ha ha0 (by rw [ha1]; exact one_ne_zero)
  filter_upwards [Metric.ball_mem_nhds (0 : K) hr] with x hx
  intro hne
  obtain ⟨hsmall,hclose⟩ := hradius x hne (by simpa [Metric.mem_ball] using hx)
  have hs := sigma_hasSum hd.le ha hsmall
  exact ⟨_, ⟨hs,sigma_absolute hd.le ha hsmall⟩, by simpa [ha1] using hclose _ hs⟩

end Q484.Signed
