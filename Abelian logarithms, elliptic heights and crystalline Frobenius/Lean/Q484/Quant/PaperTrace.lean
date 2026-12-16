import Q484.Quant.DiscError
import Q484.Quant.DiscOverhead
import Q484.Quant.DiscTolerance

namespace Q484.Quant
open Q484.Criterion Q484.Scales Q484.MovingCompare Q484.Spectral Filter Real

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

theorem paper_trace_error {U x y z : ℝ} (hu : 8 ≤ U)
    (hx : x ≤ (2 : ℝ)^(-(U^380))) (hy : y ≤ (2 : ℝ)^(-(U^390)))
    (hz : z ≤ (2 : ℝ)^(-(U^380))) :
    x + y + z ≤ (2 : ℝ)^(-(U^350)) := by
  have h1 : 1 ≤ U := by linarith
  have hgap : 2 + -(U^380) ≤ -(U^350) := by
    have hm := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ U^350)
    have he := pow_le_pow_right₀ h1 (show 351 ≤ 380 by decide)
    rw [pow_succ] at he
    linarith only [hm,he,one_le_pow₀ h1 (n := 350)]
  have hy' := hy.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (neg_le_neg (pow_le_pow_right₀ h1 (show 380 ≤ 390 by decide))))
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hgap)
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_two]
  linarith only [hx,hy',hz,Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (-(U^380))]

theorem paper_trace_budget {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a α : ℝ} (ha : 0 < a) (hα : 0 < α) (C : ℝ)
    (p q e E L w : ℕ) {b c d : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (hd : b+c+3 < d) :
    ∀ᶠ i in atTop,
      let U := (auxU k (m i) : ℝ)
      let γ := (sqrt (1 + 4 * ((U^20)⁻¹)^2) - 1) / 2
      let ε := (U^100)⁻¹
      let copies := (auxU k (m i))^100
      let P := precision a (m i) (D i)
      let tol := (2 : ℝ)^(-(U^350))
      (∀ (n r deg trunc bits width : ℕ) (T : Type) [Fintype T] [Nonempty T] (diam delta ideal : ℝ),
        (n : ℝ) ≤ U → r ≤ m i ^ p → deg ≤ m i ^ q → Fintype.card T ≤ m i ^ e →
        0 ≤ diam → diam ≤ 2 → delta ≤ U →
        (trunc : ℝ) ≤ (m i : ℝ) * smoothR (m i)^C → 0 < width →
        3 * (bits : ℝ) + 2 * (log width / log 2) ≤ 2 * U → 0 ≤ ideal → ideal ≤ U →
        DiscTolerance trunc (upperQ α (m i) (D i)) bits width copies ideal diam tol (4 * U^102) ∧
        0 ≤ γ ∧ ε + (1 + 2 * γ) * ε + 4 * γ * (U^3)⁻¹ * n ≤ γ / 2 ∧
        diam * (log (Fintype.card (PairedIndex r deg T)) / log 2) ≤ U^2 ∧
        1 + delta * (log 3 / log 2) + U^2 < (copies : ℝ) * γ / 2) ∧
      (∀ (ι V : Type) [Fintype ι] [DecidableEq ι] (places : Finset V) (N : ℕ),
        places.card ≤ m i ^ E → N ≤ m i ^ L → Fintype.card ι ≤ w →
        ∀ x z : ℝ, x ≤ (2:ℝ) ^ (-(U^380)) → z ≤ (2:ℝ) ^ (-(U^380)) →
        x + (∑ _v ∈ places, ∑ _i : ι → Fin N, discTraceError P (smoothR (m i)) b c d) +
          z ≤ tol) := by
  filter_upwards [disc_overhead h hk hα C p q e,disc_error_sum h k E L w hb hc hd,
    h.D_top.eventually (eventually_ge_atTop 1)] with i oh err hi
  intro U γ ε copies P tol
  have hu : 8 ≤ U := oh.1.hu
  constructor
  · intro n r deg trunc bits width T _ _ diam delta ideal hn hr hdeg ht hdiam h2 hdelta
      htr hw hsize hideal hi'
    have hcop : (copies : ℝ) ≤ U^100 := by unfold copies U; rw [Nat.cast_pow]
    exact ⟨disc_tolerance_of_profile oh.1 htr hw (disc_size hu hw hcop hsize hideal hi' hdiam h2),
      oh.2 n r deg T diam delta hn hr hdeg ht hdiam (h2.trans (by linarith)) hdelta⟩
  · intro ι V _ _ places N hv hn hw x z hx hz
    have hP : (m i : ℝ) ≤ P :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow
        (show (1:ℝ) ≤ D i by exact_mod_cast hi) (by positivity : 0 ≤ 2*a))
    exact paper_trace_error hu hx (err P hP ι V places N hv hn hw) hz

end Q484.Quant

