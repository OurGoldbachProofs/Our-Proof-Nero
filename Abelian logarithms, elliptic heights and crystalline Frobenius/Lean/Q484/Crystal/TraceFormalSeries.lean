import Q484.Crystal.PowerComplete

namespace Q484.Crystal
open IsLocalRing
variable {K : Type*} [Field K]

open Polynomial in
private theorem trace_cubic_lift (a b c : PowerSeries K)
    (ha : PowerSeries.constantCoeff a = -1) (hb : PowerSeries.constantCoeff b = 0)
    (hc : PowerSeries.constantCoeff c = 0) :
    ∃ u : (PowerSeries K)ˣ, PowerSeries.constantCoeff (u : PowerSeries K) = 1 ∧
      (u : PowerSeries K)^3 + (a * (u : PowerSeries K)^2 + b * (u : PowerSeries K) + c) = 0 := by
  have : IsAdicComplete (maximalIdeal K) K := by
    rw [(maximalIdeal K).eq_bot_of_prime]
    infer_instance
  have := powerSeries_complete K
  let I := maximalIdeal (PowerSeries K)
  have mem (x : PowerSeries K) : x ∈ I ↔ PowerSeries.constantCoeff x = 0 := by
    rw [show I = _ from PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton,
      PowerSeries.X_dvd_iff]
  let p : Polynomial (PowerSeries K) := X^3 + (C a * X^2 + C b * X + C c)
  have hm : p.Monic := by
    unfold p
    apply monic_X_pow_add
    compute_degree!
  have h₀ : p.eval 1 ∈ I := by
    rw [mem]
    simp [p, ha, hb, hc]
  have hd : IsUnit (p.derivative.eval 1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    suffices PowerSeries.constantCoeff (p.derivative.eval 1) = 1 by rw [this]; exact isUnit_one
    simp [p, derivative_mul, derivative_pow, ha, hb]
    rw [show (3 : PowerSeries K) = 2 + 1 by ring, map_add, map_one]
    ring
  obtain ⟨u,hu,he⟩ := HenselianRing.is_henselian (I := I) p hm 1 h₀
    (hd.map (Ideal.Quotient.mk I))
  rw [mem, map_sub, map_one, sub_eq_zero] at he
  have hunit := PowerSeries.isUnit_iff_constantCoeff.mpr (show IsUnit (PowerSeries.constantCoeff u)
    by rw [he]; exact isUnit_one)
  refine ⟨hunit.unit, he, ?_⟩
  simpa [Polynomial.IsRoot, p] using hu

open PowerSeries

set_option maxHeartbeats 800000 in
theorem trace_formal_series_unit (V : WeierstrassCurve K) :
    ∃ u : (PowerSeries K)ˣ, constantCoeff (u : PowerSeries K) = 1 ∧
      let w := X^3 * (u : PowerSeries K)
      w = X^3 + C V.a₁*X*w + C V.a₂*X^2*w + C V.a₃*w^2 + C V.a₄*X*w^2 + C V.a₆*w^3 := by
  obtain ⟨u,hu,eq⟩ := trace_cubic_lift (C V.a₁*X + C V.a₂*X^2 - 1)
    ((C V.a₃ + C V.a₄*X)*X^3) (C V.a₆*X^6) (by simp) (by simp) (by simp)
  let v : PowerSeries K := ↑u⁻¹
  have hv : (u : PowerSeries K) * v = 1 := u.mul_inv
  refine ⟨u⁻¹, ?_, ?_⟩
  · have h := congrArg constantCoeff hv
    rw [map_mul, hu, one_mul, map_one] at h
    exact h
  · have e : 1 + ((C V.a₁*X + C V.a₂*X^2 - 1)*v +
        ((C V.a₃ + C V.a₄*X)*X^3)*v^2 + C V.a₆*X^6*v^3) = 0 := by
      linear_combination v^3 * eq -
        (((u : PowerSeries K)*v)^2 + (u : PowerSeries K)*v + 1 +
        (C V.a₁*X + C V.a₂*X^2 - 1)*v*((u : PowerSeries K)*v + 1) +
        ((C V.a₃ + C V.a₄*X)*X^3)*v^2) * hv
    dsimp only [v] at e ⊢
    linear_combination -X^3 * e

theorem trace_formal_series (V : WeierstrassCurve K) :
    ∃ w : PowerSeries K, constantCoeff w = 0 ∧
      w = X^3 + C V.a₁*X*w + C V.a₂*X^2*w + C V.a₃*w^2 + C V.a₄*X*w^2 + C V.a₆*w^3 := by
  obtain ⟨u,_,h⟩ := trace_formal_series_unit V
  exact ⟨X^3 * (u : PowerSeries K), by simp, h⟩

end Q484.Crystal

