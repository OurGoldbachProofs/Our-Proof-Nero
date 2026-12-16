import Q473Plus.Lie.TripleNorm
namespace Q473Plus.Lie.Triple

theorem lift {K V : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedAddCommGroup V] [Module K V] [IsUltrametricDist V]
    [CompleteSpace V] [IsUltrametricDist (Coords V)]
    (b : V →ₗ[K] V →ₗ[K] V) (bound : ∀ x y, ‖b x y‖ ≤ ‖x‖ * ‖y‖)
    (jac : ∀ x y z, b x (b y z) + b y (b z x) + b z (b x y) = 0)
    (skew : ∀ x y, b x y = -b y x) (alt : ∀ x, b x x = 0)
    (cont : Continuous (residual b))
    (P : Coords V →+ Coords V) (Q : V →+ Coords V) (x : Coords V)
    (φ : Coords V →+ K) (hφ : ∀ w, ‖φ w‖ ≤ ‖w‖)
    {r : ℝ} (hr : 0 < r) (hlt : r < 1) (hx : ‖x‖ ≤ r⁻¹) (detect : r ≤ ‖φ x‖)
    (base : ‖residual b x‖ ≤ r^10)
    (hp : ∀ w, ‖P w‖ ≤ r⁻¹*‖w‖) (hQ : ∀ w, ‖Q w‖ ≤ r⁻¹*‖w‖)
    (initial : ∀ w, ‖differential b x (P w) + Q (boundary b x w) - w‖ ≤ r^4 * ‖w‖) :
    ∃ y : Coords V, ‖y‖ ≤ r⁻¹ ∧ r ≤ ‖φ y‖ ∧ b y.1 y.2.1 = y.2.2 ∧
      b y.2.2 y.1 = (2 : K) • y.1 ∧ b y.2.1 y.2.2 = (2 : K) • y.2.1 := by
  have margin : (r⁻¹)^2*r^10 ≤ r^4 := by
    rw [show (r⁻¹)^2*r^10 = r^8 by field_simp]
    exact pow_le_pow_of_le_one hr.le hlt.le (by decide)
  obtain ⟨y,hy,he⟩ := correct b bound jac skew alt cont P Q x
    (by positivity : 0 ≤ r^10) (by positivity : 0 ≤ r⁻¹) (by positivity : 0 ≤ r^4)
    (pow_lt_one₀ hr.le hlt (by decide)) margin base hp hQ initial
  rw [show r⁻¹*r^10 = r^9 by field_simp] at hy
  have hsmall : dist y x < r := hy.trans_lt (by
    calc
      r^9 < r^1 := (pow_le_pow_of_le_one hr.le hlt.le (by decide : 2 ≤ 9)).trans_lt
        (by rw [pow_two,pow_one]; exact mul_lt_of_lt_one_right hr hlt)
      _ = r := pow_one _)
  refine ⟨y,?_,?_,he⟩
  · have h := IsUltrametricDist.dist_triangle_max y x 0
    rw [dist_zero_right,dist_zero_right] at h
    exact h.trans (max_le (hsmall.le.trans (hlt.le.trans (one_le_inv₀ hr |>.mpr hlt.le))) hx)
  · have h := IsUltrametricDist.dist_triangle_max (φ x) (φ y) 0
    rw [dist_zero_right,dist_zero_right,dist_comm,dist_eq_norm,← map_sub] at h
    rw [dist_eq_norm] at hsmall
    exact (le_max_iff.mp (detect.trans h)).resolve_left (not_le.mpr ((hφ _).trans_lt hsmall))

end Q473Plus.Lie.Triple
