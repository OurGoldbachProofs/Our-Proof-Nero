import Q484.Crystal.KahlerSmooth
import Q484.Signed.SigmaAnalyticChart
import Q484.Signed.SigmaLaurentDerivative

namespace Q484.Signed
open KaehlerDifferential PowerSeries

noncomputable def sigmaInvariantForm (K : Type*) [Field K] {U : Type*} [Field U] [Algebra K U]
    (x y : U) : KaehlerDifferential K U := (2*y)⁻¹ • D K U x

variable {K U : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [Field U] [Algebra K U]

private theorem sigma_chart_dx {E : WeierstrassCurve K} {v : PowerSeries K}
    (d : SigmaFormalChart E v) (hw : d.w ≠ 0) :
    (X * derivative (1 + X^2*v) - 2*(1 + X^2*v)) * d.w = -2 * X^3 := by
  have dw := sigma_chart_derivative_w E d.t d.w d.zero_t d.zero_w d.equation d.tangent
  have det : derivative d.t * d.w - d.t * derivative d.w = -2*d.w := by
    rw [d.tangent,dw]
    linear_combination 3 * d.equation
  let z := 1 + X^2*v
  have hc : z * d.w = X^2*d.t := d.coordinate
  have he := congrArg (fun a : PowerSeries K => derivative a) hc
  change derivative (z*d.w) = derivative (X^2*d.t) at he
  rw [Derivation.leibniz, Derivation.leibniz, show derivative (X^2 : PowerSeries K) = 2*X by
    rw [pow_two, Derivation.leibniz, derivative_X, smul_eq_mul]; ring] at he
  simp only [smul_eq_mul] at he
  change (X * derivative z - 2*z)*d.w = -2 * X^3
  apply mul_right_cancel₀ hw
  linear_combination X*d.w*he - (X*derivative d.w + 2*d.w)*hc + X^3*det

theorem sigma_chart_y {E : WeierstrassCurve K} (F : U →ₐ[K] LaurentSeries K)
    (x y : U) {v : PowerSeries K} (d : SigmaFormalChart E v)
    (ox : (F x).order = -2) (oy : (F y).order = -3)
    (hx : algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * F x =
      algebraMap (PowerSeries K) (LaurentSeries K) (1+X^2*v))
    (ht : -F x / F y = algebraMap (PowerSeries K) (LaurentSeries K) d.t) :
    F y * algebraMap (PowerSeries K) (LaurentSeries K) d.w = -1 := by
  have nx : F x ≠ 0 := by intro e; rw [e,HahnSeries.order_zero] at ox; omega
  have ny : F y ≠ 0 := by intro e; rw [e,HahnSeries.order_zero] at oy; omega
  have nx2 : algebraMap (PowerSeries K) (LaurentSeries K) (X^2) ≠ 0 :=
    fun h => pow_ne_zero 2 (PowerSeries.X_ne_zero (R := K))
      (IsFractionRing.injective (PowerSeries K) (LaurentSeries K) (h.trans (map_zero _).symm))
  have he : F x * algebraMap (PowerSeries K) (LaurentSeries K) d.w =
      algebraMap (PowerSeries K) (LaurentSeries K) d.t := by
    apply mul_left_cancel₀ nx2
    rw [← mul_assoc,hx,← map_mul,d.coordinate,map_mul]
  apply mul_left_cancel₀ nx
  rw [mul_left_comm, he, mul_comm (F y), ← (div_eq_iff ny).mp ht, mul_neg_one]

theorem sigma_kahler_of_dx (E : WeierstrassCurve K) (F : U →ₐ[K] LaurentSeries K)
    (x y : U) (δ : Derivation K U U) (h1 : E.a₁ = 0) (h3 : E.a₃ = 0)
    (oy : (F y).order = -3)
    (src : y^2 + algebraMap K U E.a₁*x*y + algebraMap K U E.a₃*y =
      x^3 + algebraMap K U E.a₂*x^2 + algebraMap K U E.a₄*x + algebraMap K U E.a₆)
    (gen : IntermediateField.adjoin K ({x,y} : Set U) = ⊤)
    (dx : δ x = 2*y) :
    (∀ a : U, D K U a = δ a • sigmaInvariantForm K x y) ∧ δ x = 2*y ∧
      δ y = 3*x^2 + 2*algebraMap K U E.a₂*x + algebraMap K U E.a₄ := by
  letI : CharZero U := charZero_of_injective_algebraMap (algebraMap K U).injective
  have hn : 2*y ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    intro h
    rw [h,map_zero,HahnSeries.order_zero] at oy
    omega
  have heq : (E.toAffine.map (algebraMap K U)).Equation x y := by
    rw [WeierstrassCurve.Affine.equation_iff']
    exact sub_eq_zero.mpr src
  have rel := Q484.Crystal.weierstrass_differential E.toAffine heq
  simp only [h1,h3,map_zero,zero_mul,zero_sub,add_zero,neg_smul] at rel
  let r := 3*x^2 + 2*algebraMap K U E.a₂*x + algebraMap K U E.a₄
  have hyD : D K U y = r • sigmaInvariantForm K x y := by
    have ex : (2*y) • D K U y = r • D K U x := by
      apply sub_eq_zero.mp
      rw [sub_eq_add_neg, add_comm]
      exact rel
    unfold sigmaInvariantForm
    rw [smul_comm r, ← ex, inv_smul_smul₀ hn]
  have dy : δ y = r := by
    have e := congrArg δ.liftKaehlerDifferential hyD
    unfold sigmaInvariantForm at e
    rw [map_smul, map_smul, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D, dx, smul_eq_mul, smul_eq_mul,
      inv_mul_cancel₀ hn, mul_one] at e
    exact e
  refine ⟨?_,dx,dy⟩
  intro a
  have ha : a ∈ IntermediateField.adjoin K ({x,y} : Set U) := by rw [gen]; trivial
  induction ha using IntermediateField.adjoin_induction with
  | mem z hz =>
    rcases hz with rfl | hz
    · rw [dx,sigmaInvariantForm,smul_inv_smul₀ hn]
    · obtain rfl : z = y := hz
      rw [dy,hyD]
  | algebraMap z => simp
  | add a b _ _ ha hb => rw [map_add,map_add,ha,hb,add_smul]
  | mul a b _ _ ha hb =>
    rw [Derivation.leibniz,Derivation.leibniz,ha,hb,add_smul,smul_assoc,smul_assoc]
  | inv a _ ha => rw [Derivation.leibniz_inv,Derivation.leibniz_inv,ha,smul_assoc]


theorem sigma_kahler_coordinates (E : WeierstrassCurve K) (F : U →ₐ[K] LaurentSeries K)
    (x y : U) (δ : Derivation K U U) (h1 : E.a₁ = 0) (h3 : E.a₃ = 0)
    (oy : (F y).order = -3)
    (src : y^2 + algebraMap K U E.a₁*x*y + algebraMap K U E.a₃*y =
      x^3 + algebraMap K U E.a₂*x^2 + algebraMap K U E.a₄*x + algebraMap K U E.a₆)
    (gen : IntermediateField.adjoin K ({x,y} : Set U) = ⊤)
    {v : PowerSeries K} (d : SigmaFormalChart E v)
    (hx : algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * F x =
      algebraMap (PowerSeries K) (LaurentSeries K) (1+X^2*v))
    (hy : F y * algebraMap (PowerSeries K) (LaurentSeries K) d.w = -1)
    (hd : ∀ j : ℤ, (F (δ x)).coeff (j-1) = (j : K)*(F x).coeff j) :
    (∀ a : U, D K U a = δ a • sigmaInvariantForm K x y) ∧ δ x = 2*y ∧
      δ y = 3*x^2 + 2*algebraMap K U E.a₂*x + algebraMap K U E.a₄ := by
  have hw : algebraMap (PowerSeries K) (LaurentSeries K) d.w ≠ 0 := by
    intro h
    rw [h,mul_zero] at hy
    exact neg_ne_zero.mpr one_ne_zero hy.symm
  have dx : δ x = 2*y := by
    have he := (sigma_laurent_deriv_iff 2 _ _ (F (δ x)) hx).mp
      (fun i => by simpa only [add_sub_cancel_right] using hd (i+1))
    norm_num only [Nat.cast_ofNat, map_ofNat] at he
    have hx3 : algebraMap (PowerSeries K) (LaurentSeries K) (X^3) ≠ 0 :=
      fun h => pow_ne_zero 3 (PowerSeries.X_ne_zero (R := K))
        (IsFractionRing.injective (PowerSeries K) (LaurentSeries K) (h.trans (map_zero _).symm))
    apply F.injective
    change F (δ x) = F (2*y)
    apply mul_left_cancel₀ hx3
    apply mul_right_cancel₀ hw
    rw [he, ← map_mul, sigma_chart_dx d (fun h => hw (by rw [h,map_zero])),
      map_mul, map_neg, map_ofNat, map_mul, map_ofNat]
    linear_combination -2*algebraMap (PowerSeries K) (LaurentSeries K) (X^3)*hy
  exact sigma_kahler_of_dx E F x y δ h1 h3 oy src gen dx

end Q484.Signed
