import Mathlib

namespace Q484.Crystal

variable {A : Type*} [CommRing A]

theorem trace_transport_adj (P R : Matrix (Fin 2) (Fin 2) A)
    (h : P.det = 1) (hR : P * R = 1) : P = R.adjugate := by
  have hd := congrArg Matrix.det hR
  rw [Matrix.det_mul,h,one_mul,Matrix.det_one] at hd
  calc
    P = P * (R * R.adjugate) := by rw [Matrix.mul_adjugate,hd,one_smul,mul_one]
    _ = R.adjugate := by rw [← mul_assoc,hR,one_mul]

theorem trace_transport_adj_entries (P R : Matrix (Fin 2) (Fin 2) A)
    (h : P.det = 1) (hR : P * R = 1)
    (p : A → Prop) (neg : ∀ x, p x → p (-x)) (bound : ∀ i j, p (R i j)) :
    ∀ i j, p (P i j) := by
  rw [trace_transport_adj P R h hR, Matrix.adjugate_fin_two]
  intro i j
  fin_cases i <;> fin_cases j
  · exact bound 1 1
  · exact neg _ (bound 0 1)
  · exact neg _ (bound 1 0)
  · exact bound 0 0

variable {σ K : Type*} [NormedField K]

theorem trace_transport_adj_mv (P R : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (h : P.det = 1) (hR : P * R = 1) (d : σ →₀ ℕ) (B : ℝ)
    (bound : ∀ i j, ‖MvPowerSeries.coeff d (R i j)‖ ≤ B) :
    ∀ i j, ‖MvPowerSeries.coeff d (P i j)‖ ≤ B :=
  trace_transport_adj_entries P R h hR (fun f => ‖MvPowerSeries.coeff d f‖ ≤ B)
    (fun _ hx => by simpa only [map_neg,norm_neg] using hx) bound

theorem trace_transport_adj_series (P R : Matrix (Fin 2) (Fin 2) (PowerSeries K))
    (h : P.det = 1) (hR : P * R = 1) (d : ℕ) (B : ℝ)
    (bound : ∀ i j, ‖PowerSeries.coeff d (R i j)‖ ≤ B) :
    ∀ i j, ‖PowerSeries.coeff d (P i j)‖ ≤ B :=
  trace_transport_adj_entries P R h hR (fun f => ‖PowerSeries.coeff d f‖ ≤ B)
    (fun _ hx => by simpa only [map_neg,norm_neg] using hx) bound

end Q484.Crystal
