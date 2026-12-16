import Q484.Crystal.TraceSlopeBallBound

namespace Q484.Crystal
open WeierstrassCurve.Affine
set_option maxHeartbeats 800000

private theorem trace_unscale_norm {K : Type*} [NormedField K] (d x : K) (hd : d ≠ 0)
    (r : ℝ) (h : ‖d*x‖ ≤ 1 / r) : ‖x‖ ≤ ‖d‖⁻¹ / r := by
  rw [norm_mul] at h
  have e := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (norm_nonneg d))
  rwa [← mul_assoc,inv_mul_cancel₀ (norm_pos_iff.mpr hd).ne',one_mul,
    ← mul_div_assoc,mul_one] at e

theorem trace_slope_ball_scaled {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CharZero K] [DecidableEq K] (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (ha : ‖W.a₄‖ ≤ 1) (hb : ‖W.a₆‖ ≤ 1)
    (N : ℕ) (positive : 0 < N)
    (card : Nat.card {P : W.Point // N • P = 0} = N^2)
    (D : K) (hd : D ≠ 0) (X Y b : W.Point → K)
    (hx : ∀ P : W.Point, N • P = 0 → P ≠ 0 → affineCoords W P false = D^2 * X P)
    (hy : ∀ P : W.Point, N • P = 0 → P ≠ 0 → affineCoords W P true = D^3 * Y P)
    (add : ∀ P Q : W.Point, N • P = 0 → N • Q = 0 → P ≠ 0 → Q ≠ 0 → X P ≠ X Q →
      b (P+Q) = b P + b Q - (Y P - Y Q)/(X P - X Q))
    (T : W.Point) (hT : N • T = 0) (nz : T ≠ 0) :
    ‖X T‖ ≤ (‖D‖⁻¹)^2 / ‖(N : K)‖^2 ∧ ‖b T‖ ≤ ‖D‖⁻¹ / ‖(N : K)‖^2 := by
  have scaled := trace_slope_ball_bound W h₁ h₂ h₃ ha hb N positive card (fun P => D*b P)
  have bound : ‖affineCoords W T false‖ ≤ 1 / ‖(N : K)‖^2 ∧
      ‖D*b T‖ ≤ 1 / ‖(N : K)‖^2 := by
    refine scaled ?_ T hT nz
    intro P Q hP hQ p q ne
    rw [hx P hP p,hx Q hQ q] at ne
    have sep : X P ≠ X Q := fun e => ne (congrArg (D^2 * ·) e)
    rw [hx P hP p,hx Q hQ q,hy P hP p,hy Q hQ q,add P Q hP hQ p q sep,
      ← mul_sub,← mul_sub]
    field_simp [sub_ne_zero.mpr sep]
    <;> ring
  rw [hx T hT nz] at bound
  refine ⟨?_,trace_unscale_norm D _ hd _ bound.2⟩
  simpa only [norm_pow,inv_pow] using
    trace_unscale_norm (D^2) _ (pow_ne_zero 2 hd) _ bound.1

end Q484.Crystal
