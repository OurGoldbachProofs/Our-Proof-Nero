import Q484.TraceNext.TileBoundary

namespace Q484.TraceNext
open Q484.Tensor Q484.Scales Filter

set_option maxHeartbeats 1500000 in
/-- The maximal signed displacement of the entire alphabet, including
all monomials, obeys the same uniform rectangular boundary estimate. -/
theorem localBoundary {m D : ℕ → ℕ} (h : PaperScale m D) (k : ℕ)
    {w : ℕ} (hw : 0 < w) {η : ℝ} (hη : 0 < η) (C c : ℝ) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      ∀ {b : ℕ} (x : Fin w → Fin b → ℤ) (d : ℕ) (a : ℝ)
        (U : Fin k → ℕ) (B : ℕ) (V : Fin w → ℕ),
        (∀ j, x j ≠ 0) → 0 < d → 0 ≤ a →
        (D i:ℝ)^(η + a*k*(w:ℝ)) * (∏ j, ‖x j‖) ≤ (d:ℝ) →
        (∀ t, (U t:ℝ) ≤ (m i:ℝ)*(D i:ℝ)^a*R^C) →
        (B:ℝ) ≤ R^c → (∀ j, (V j:ℝ) ≤ ‖x j‖) →
        let q := sideMultiplier (fun j => ‖x j‖) (D i) (a*k) η
        R^16 * (((∏ j, q j : ℕ):ℝ) / d +
          ∑ j, ((B * ((∏ t, U t) * V j) : ℕ):ℝ) / ((m i)^k * q j : ℕ)) ≤ 1 := by
  filter_upwards [tileBoundary h hw hη (c+C*k) ((16:ℕ):ℝ),
    h.m_top.eventually (eventually_gt_atTop 0)] with i boundary hm
  intro R b x d a U B V hx hd ha budget hu hb hv q
  have hR : 0 < R := smoothR_pos _
  have hprod : (∏ t, (U t:ℝ)) ≤ ((m i:ℝ)*(D i:ℝ)^a*R^C)^k := by
    calc
      _ ≤ ∏ _t : Fin k, ((m i:ℝ)*(D i:ℝ)^a*R^C) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun t _ => hu t)
      _ = _ := by simp
  let δ := fun j => ((B * ((∏ t, U t) * V j) : ℕ) : ℤ)
  have hδ : ∀ j, ((δ j).natAbs:ℝ) ≤ (((m i)^k:ℕ):ℝ)*‖x j‖*(D i:ℝ)^(a*k)*R^(c+C*k) := by
    intro j
    simp only [δ, Int.natAbs_natCast]
    simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow]
    calc
      _ ≤ R^c * (((m i:ℝ)*(D i:ℝ)^a*R^C)^k * ‖x j‖) :=
        mul_le_mul hb (mul_le_mul hprod (hv j) (by positivity) (by positivity))
          (by positivity) (by positivity)
      _ = (m i:ℝ)^k * ‖x j‖ * (D i:ℝ)^(a*k) * R^(c+C*k) := by
        rw [Real.rpow_add hR, Real.rpow_mul_natCast hR.le,
          Real.rpow_mul_natCast (Nat.cast_nonneg (D i)), mul_pow, mul_pow]
        ring
  have hfinal := (boundary x d ((m i)^k) (a*k) δ hx hd (pow_pos hm _) (by positivity)
    budget hδ).2
  simpa only [δ, Int.natAbs_natCast, Real.rpow_natCast, q, R] using hfinal

end Q484.TraceNext
