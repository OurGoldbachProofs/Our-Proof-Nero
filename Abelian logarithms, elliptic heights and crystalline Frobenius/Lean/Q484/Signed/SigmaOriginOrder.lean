import Q484.Signed.SigmaFunctionDisc
namespace Q484.Signed
open HahnSeries WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
variable {K U : Type*} [Field K] [Field U] [Algebra K U]

noncomputable def sigmaOriginOrder (F : U →ₐ[K] LaurentSeries K) :
    Uˣ →* Multiplicative ℤ where
  toFun z := Multiplicative.ofAdd (F (z : U)).order
  map_one' := by simp
  map_mul' x y := by
    change Multiplicative.ofAdd (F ((x : U) * (y : U))).order =
      Multiplicative.ofAdd ((F (x : U)).order + (F (y : U)).order)
    rw [map_mul, order_mul (show F (x : U) ≠ 0 from fun h => x.ne_zero (F.injective (h.trans (map_zero F).symm)))
      (show F (y : U) ≠ 0 from fun h => y.ne_zero (F.injective (h.trans (map_zero F).symm)))]

theorem sigmaOriginOrder_scalar (F : U →ₐ[K] LaurentSeries K) (z : Uˣ) (a : K)
    (hz : (z : U) = algebraMap K U a) : sigmaOriginOrder F z = 1 := by
  change Multiplicative.ofAdd (F (z : U)).order = 1
  rw [hz, F.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
  have ha : a ≠ 0 := by intro h; rw [h, map_zero] at hz; exact z.ne_zero hz
  have hn : (HahnSeries.single (0 : ℤ) a).coeff 0 ≠ 0 := by simpa using ha
  change Multiplicative.ofAdd (HahnSeries.single (0 : ℤ) a).order = Multiplicative.ofAdd 0
  apply congrArg Multiplicative.ofAdd
  refine le_antisymm (order_le_of_coeff_ne_zero hn)
    ((le_order_iff_forall (ne_zero_of_coeff_ne_zero hn)).mpr ?_)
  intro i hi
  exact coeff_single_of_ne (by omega)

theorem sigmaOriginOrder_pole (F : U →ₐ[K] LaurentSeries K) (x : U)
    (hx : (F x).order = -2) (z : Uˣ) (a : K)
    (hz : (z : U) = x - algebraMap K U a) : (sigmaOriginOrder F z).toAdd = -2 := by
  change (F (z : U)).order = -2
  have hc (i : ℤ) (hi : i ≤ -2) : (F (z : U)).coeff i = (F x).coeff i := by
    rw [hz, map_sub, F.commutes, coeff_sub, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
      coeff_single_of_ne (by omega), sub_zero]
  have nz : (F (z : U)).coeff (-2) ≠ 0 := by
    rw [hc _ le_rfl, ← hx, ne_eq, coeff_order_eq_zero]
    intro h
    rw [h, order_zero] at hx
    omega
  refine le_antisymm (order_le_of_coeff_ne_zero nz)
    ((le_order_iff_forall (ne_zero_of_coeff_ne_zero nz)).mpr ?_)
  intro i hi
  rw [hc i hi.le]
  exact coeff_eq_zero_of_lt_order (by omega)

end Q484.Signed


