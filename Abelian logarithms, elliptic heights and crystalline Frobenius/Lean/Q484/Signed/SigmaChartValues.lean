import Q484.Signed.SigmaRadius
import Q484.Signed.SigmaProduct

namespace Q484.Signed
open PowerSeries Filter Topology

variable {K : Type*} [NormedField K]

private theorem SeriesValue.chartConst (x a : K) : SeriesValue x (C a) a := by
  constructor
  · convert hasSum_single 0 (f := fun n : ℕ => coeff n (C a) * x ^ n)
      (by intro n hn; simp [coeff_C, hn]) using 1
    simp
  · exact (hasSum_single 0 (by intro n hn; simp [coeff_C, hn])).summable

private theorem SeriesValue.chartAdd {x a b : K} {A B : PowerSeries K}
    (ha : SeriesValue x A a) (hb : SeriesValue x B b) :
    SeriesValue x (A + B) (a + b) := by
  constructor
  · simpa only [map_add, add_mul] using ha.1.add hb.1
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (ha.2.add hb.2)
    intro n
    simp only [map_add, add_mul]
    exact norm_add_le _ _

private theorem chart_bound_pos {f : PowerSeries K} {A B : ℝ}
    (h : ∀ n, ‖coeff n f‖ ≤ A * B ^ n) (n : ℕ) :
    ‖coeff n f‖ ≤ (|A| + 1) * (|B| + 1) ^ n := by
  refine (h n).trans ((le_abs_self _).trans ?_)
  rw [abs_mul, abs_pow]
  gcongr <;> linarith

variable [CompleteSpace K]

theorem sigma_chart_equation_value {t w : PowerSeries K} {a₂ a₄ a₆ x a b : K}
    (he : w = t ^ 3 + C a₂ * t ^ 2 * w + C a₄ * t * w ^ 2 + C a₆ * w ^ 3)
    (ha : SeriesValue x t a) (hb : SeriesValue x w b) :
    b = a ^ 3 + a₂ * a ^ 2 * b + a₄ * a * b ^ 2 + a₆ * b ^ 3 := by
  have hv := (((ha.pow 3).chartAdd (((SeriesValue.chartConst x a₂).mul (ha.pow 2)).mul hb)).chartAdd
    (((SeriesValue.chartConst x a₄).mul ha).mul (hb.pow 2))).chartAdd
    ((SeriesValue.chartConst x a₆).mul (hb.pow 3))
  rw [← he] at hv
  exact hb.1.unique hv.1

theorem sigma_chart_values {t w : PowerSeries K} {a₂ a₄ a₆ : K} {A B C₀ D : ℝ}
    (ht : constantCoeff t = 0) (ht1 : coeff 1 t = 1)
    (he : w = t ^ 3 + C a₂ * t ^ 2 * w + C a₄ * t * w ^ 2 + C a₆ * w ^ 3)
    (bt : ∀ n, ‖coeff n t‖ ≤ A * B ^ n) (bw : ∀ n, ‖coeff n w‖ ≤ C₀ * D ^ n) :
    ∀ᶠ x : K in 𝓝 0, x ≠ 0 → ∃ a b, SeriesValue x t a ∧ SeriesValue x w b ∧
      a ≠ 0 ∧ b ≠ 0 := by
  have ht0 : coeff 0 t = 0 := by rw [coeff_zero_eq_constantCoeff, ht]
  have ht' := chart_bound_pos bt
  have hw' := chart_bound_pos bw
  have hB : 0 < |B| + 1 := by positivity
  have hD : 0 < |D| + 1 := by positivity
  obtain ⟨r, hr, hrad⟩ := sigma_linear_radius (a := fun i => coeff i t)
    hB (by positivity : 0 < |A| + 1) ht' ht0 (by rw [ht1]; exact one_ne_zero)
  filter_upwards [Metric.ball_mem_nhds (0 : K) hr,
    Metric.ball_mem_nhds (0 : K) (one_div_pos.mpr hD)] with x hx hy
  intro hx0
  obtain ⟨hs, hc⟩ := hrad x hx0 (by simpa [Metric.mem_ball] using hx)
  have hd : ‖x‖ * (|D| + 1) < 1 := (lt_div_iff₀ hD).mp (by simpa [Metric.mem_ball] using hy)
  have ha : SeriesValue x t (∑' n, coeff n t * x ^ n) :=
    ⟨sigma_hasSum hB.le ht' hs, sigma_absolute hB.le ht' hs⟩
  have hb : SeriesValue x w (∑' n, coeff n w * x ^ n) :=
    ⟨sigma_hasSum hD.le hw' hd, sigma_absolute hD.le hw' hd⟩
  have hn : (∑' n, coeff n t * x ^ n) ≠ 0 := by
    intro hz
    have hh := hc _ ha.1
    rw [hz, zero_sub, norm_neg] at hh
    exact (lt_irrefl _) hh
  refine ⟨_, _, ha, hb, hn, ?_⟩
  intro hz
  have hh := sigma_chart_equation_value he ha hb
  rw [hz] at hh
  simp at hh
  exact pow_ne_zero 3 hn hh.symm

end Q484.Signed



