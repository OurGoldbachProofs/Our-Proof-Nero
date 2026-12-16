import Q484.Signed.SigmaKernelConstant
import Q484.Crystal.TraceCurveValuations

namespace Q484.Signed
open PowerSeries WeierstrassCurve.Affine Q484.Crystal

set_option maxHeartbeats 1800000 in
theorem sigma_geometric_log_point
    {K : Type*} [Field K] [DecidableEq K]
    {E E' : WeierstrassCurve K} [E.IsElliptic] [E'.IsElliptic]
    (f : E.toAffine.Point →+ E'.toAffine.Point) [Fintype f.ker] [DecidablePred (· ∈ f.ker)]
    {U : Type*} [Field U] [Algebra K U]
    (F : U →ₐ[K] LaurentSeries K) (x y x' : U) (l : Kˣ)
    (source target : PowerSeries K) (δ : Derivation K U U)
    (dy : δ y = 3*x^2 + 2*algebraMap K U E.a₂*x + algebraMap K U E.a₄)
    (hlog : (-2 * (l : K)^2) • x' + (2 * (Fintype.card f.ker : K)) • x -
      (∑ T ∈ (Finset.univ : Finset f.ker).erase 0,
        let t := algebraMap K U (sigmaPointX (T : E.toAffine.Point))
        (2 * δ y * (x - t) - 4*y^2)/(x - t)^2) =
      algebraMap K U (sigmaKernelConstant f.ker (l : K) source target))
    (a b a' : K) (ha : traceExpansion (F x) a) (hb : traceExpansion (F y) b)
    (ha' : traceExpansion (F x') a')
    (hne : ∀ T : f.ker, T ≠ 0 → a ≠ sigmaPointX (T : E.toAffine.Point)) :
    -2 * (l : K)^2 * a' + 2 * (Fintype.card f.ker : K) * a -
      (∑ T ∈ (Finset.univ : Finset f.ker).erase 0,
        let t := sigmaPointX (T : E.toAffine.Point)
        (2 * (3*a^2 + 2*E.a₂*a + E.a₄) * (a - t) - 4*b^2)/(a - t)^2) =
      sigmaKernelConstant f.ker (l : K) source target := by
  obtain ⟨u,hu,cu⟩ := ha
  obtain ⟨v,hv,cv⟩ := hb
  obtain ⟨r,hr,cr⟩ := ha'
  let j := algebraMap (PowerSeries K) (LaurentSeries K)
  have jc (z : K) : j (C z) = algebraMap K (LaurentSeries K) z := rfl
  have ji (z : PowerSeries K) (hz : constantCoeff z ≠ 0) : j z⁻¹ = (j z)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [mul_comm, ← map_mul, PowerSeries.mul_inv_cancel z hz, map_one]
  let t := fun T : f.ker => sigmaPointX (T : E.toAffine.Point)
  let s := (Finset.univ : Finset f.ker).erase 0
  have hs : j (∑ T ∈ s,
      (2 * (3*u^2 + 2*C E.a₂*u + C E.a₄) * (u - C (t T)) - 4*v^2) *
        ((u - C (t T))^2)⁻¹) =
      F (∑ T ∈ s, (2 * δ y * (x - algebraMap K U (t T)) - 4*y^2) /
        (x - algebraMap K U (t T))^2) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl ?_
    intro T hT
    have hz : constantCoeff ((u - C (t T))^2) ≠ 0 := by
      rw [map_pow, map_sub, constantCoeff_C, cu]
      exact pow_ne_zero _ (sub_ne_zero.mpr (hne T (Finset.mem_erase.mp hT).1))
    rw [map_mul, ji _ hz, dy, div_eq_mul_inv]
    change j u = F x at hu
    change j v = F y at hv
    simp only [map_mul, map_sub, map_add, map_pow, map_inv₀, map_ofNat, jc, hu, hv,
      AlgHom.commutes]
  have e : C (-2 * (l : K)^2) * r + C (2 * (Fintype.card f.ker : K)) * u -
      (∑ T ∈ s, (2 * (3*u^2 + 2*C E.a₂*u + C E.a₄) * (u - C (t T)) - 4*v^2) *
        ((u - C (t T))^2)⁻¹) = C (sigmaKernelConstant f.ker (l : K) source target) := by
    apply IsFractionRing.injective (PowerSeries K) (LaurentSeries K)
    change j _ = j _
    rw [map_sub, hs, map_add j, map_mul j, map_mul j, jc, jc, jc]
    change j u = F x at hu
    change j r = F x' at hr
    rw [hu, hr]
    rw [Algebra.smul_def, Algebra.smul_def] at hlog
    have h := congrArg F hlog
    rw [map_sub, map_add F, map_mul F, map_mul F, F.commutes, F.commutes, F.commutes] at h
    exact h
  have ec := congrArg (constantCoeff (R := K)) e
  simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_sum, constantCoeff_inv,
    constantCoeff_C, cu, cv, cr, t, s, div_eq_mul_inv] using ec

end Q484.Signed

