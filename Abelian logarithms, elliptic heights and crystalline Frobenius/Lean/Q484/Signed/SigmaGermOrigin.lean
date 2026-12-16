import Q484.Signed.SigmaGermRadius
import Q484.Signed.SigmaGerm
import Q484.Signed.SigmaEllipticValues
import Q484.Crystal.AffineChart

namespace Q484.Signed
open PowerSeries Filter Topology Q484.Crystal

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [CharZero K]
private theorem sigma_germ_quotient {z a b c : K} {t w r : PowerSeries K} {x : LaurentSeries K}
    (tx : x * algebraMap (PowerSeries K) (LaurentSeries K) w =
      algebraMap (PowerSeries K) (LaurentSeries K) t)
    (wi : w * r = X^3) (ta : SeriesValue z t a) (wb : SeriesValue z w b)
    (iv : SeriesValue z r c) (bn : b ≠ 0) : SigmaGermValue x z (a / b) := by
  refine ⟨3,t*r,?_,?_⟩
  · rw [← wi,map_mul,map_mul,← tx,mul_comm _ x,mul_assoc]
  · have bv : b * c = z^3 := (wb.mul iv).unique_of_eq (SeriesValue.X_pow z 3) wi
    have he : z^3 * (a/b) = a*c := by
      rw [← bv,mul_comm b,mul_assoc,mul_div_cancel₀ _ bn,mul_comm]
    rw [he]
    exact ta.mul iv

set_option maxHeartbeats 420000 in
theorem sigma_germ_origin (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) {v : PowerSeries K} (d : SigmaFormalChart E v)
    (x y : LaurentSeries K) (ox : x.order = -2) (oy : y.order = -3)
    (hx : algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * x =
      algebraMap (PowerSeries K) (LaurentSeries K) (1 + X^2 * v))
    (ht : -x/y = algebraMap (PowerSeries K) (LaurentSeries K) d.t) :
    ∀ᶠ z : K in 𝓝 0, z ≠ 0 → ∀ P : E.toAffine.Point, d.atPoint z P →
      SigmaGermValue x z (affineCoords E.toAffine P false) ∧
      SigmaGermValue y z (affineCoords E.toAffine P true) := by
  let ι := algebraMap (PowerSeries K) (LaurentSeries K)
  have nx : x ≠ 0 := by intro h; rw [h,HahnSeries.order_zero] at ox; omega
  have ny : y ≠ 0 := by intro h; rw [h,HahnSeries.order_zero] at oy; omega
  have nz : ι (X^2) ≠ 0 := fun h => pow_ne_zero 2 PowerSeries.X_ne_zero
    (IsFractionRing.injective (PowerSeries K) (LaurentSeries K) (h.trans (map_zero _).symm))
  have tx : x * ι d.w = ι d.t := by
    apply mul_left_cancel₀ nz
    rw [← mul_assoc,hx,← map_mul,d.coordinate,map_mul]
  have wy : y * ι d.w = -1 := by
    apply mul_left_cancel₀ nx
    rw [mul_left_comm,tx,← ht,mul_div_cancel₀ _ ny,mul_neg_one]
  have dw := sigma_chart_derivative_w E d.t d.w d.zero_t d.zero_w d.equation d.tangent
  obtain ⟨A,B,ha,hb,h⟩ := sigma_ode_radius p E.a₂ E.a₄ E.a₆ d.t d.w d.zero_t d.zero_w d.tangent dw
  have ht1 : coeff 1 d.t = 1 := by
    have hh := congrArg constantCoeff d.tangent
    rw [← coeff_zero_eq_constantCoeff, coeff_derivative] at hh
    simpa [d.zero_t,d.zero_w] using hh
  obtain ⟨u,hw,hu⟩ := sigma_chart_cubic E d.t d.w d.zero_t d.zero_w ht1 d.equation
  obtain ⟨R,hr,ib⟩ := sigma_germ_inverse_radius (A := A) hb (fun i => (h i).2) hw hu
  have inv : u * u⁻¹ = 1 := PowerSeries.mul_inv_cancel u (by rw [hu]; exact one_ne_zero)
  have wi : d.w * u⁻¹ = X^3 := by rw [hw,mul_assoc,inv,mul_one]
  filter_upwards [Metric.ball_mem_nhds (0 : K) (one_div_pos.mpr hr)] with z hz
  intro hz0 P hp
  obtain ⟨a,b,ta,wb,bn,hp,rfl⟩ := hp
  have hzr : ‖z‖ * R < 1 := (lt_div_iff₀ hr).mp (by simpa [Metric.mem_ball] using hz)
  have iv : SeriesValue z u⁻¹ (∑' n, coeff n u⁻¹ * z^n) :=
    ⟨sigma_hasSum hr.le ib hzr,sigma_absolute hr.le ib hzr⟩
  have wy' : y * ι d.w = ι (C (-1)) := by simp only [wy,map_neg,map_one]
  exact ⟨sigma_germ_quotient tx wi ta wb iv bn,
    sigma_germ_quotient wy' wi (SeriesValue.const z (-1)) wb iv bn⟩

end Q484.Signed
