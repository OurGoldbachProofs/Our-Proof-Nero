import Q484.Signed.SigmaKahlerGenerator
import Q484.Signed.SigmaChartCoefficients
import Q484.Signed.SigmaOriginDerivatives
import Q484.Signed.SigmaCanonical
import Q484.Signed.SigmaCoordinateField
import Q484.Signed.SigmaLocalScale

namespace Q484.Signed
open PowerSeries Q484.Crystal KaehlerDifferential WeierstrassCurve.Affine

theorem sigma_scale_derivative {K : Type*} [Field K] (l : Kˣ) (z : LaurentSeries K) :
    sigmaLaurentD K (sigmaLaurentScale l z) =
      algebraMap K (LaurentSeries K) (l : K) * sigmaLaurentScale l (sigmaLaurentD K z) := by
  have hs (a : PowerSeries K) :
      sigmaLaurentD K (sigmaLaurentScale l (algebraMap (PowerSeries K) (LaurentSeries K) a)) =
      algebraMap K (LaurentSeries K) (l : K) *
        sigmaLaurentScale l (sigmaLaurentD K (algebraMap (PowerSeries K) (LaurentSeries K) a)) := by
    have hd : derivative (rescale (l : K) a) = C (l : K) * rescale (l : K) (derivative a) := by
      ext n
      rw [coeff_derivative, coeff_rescale, coeff_C_mul, coeff_rescale, coeff_derivative, pow_succ]
      ring
    have he : algebraMap (PowerSeries K) (LaurentSeries K) (C (l : K)) =
        algebraMap K (LaurentSeries K) (l : K) := by
      change ((C (l : K) : PowerSeries K) : LaurentSeries K) = _
      ext i
      rw [PowerSeries.coeff_coe,LaurentSeries.algebraMap_apply,HahnSeries.C_apply]
      by_cases hi : i = 0
      · subst i; simp
      rw [HahnSeries.coeff_single_of_ne (by omega)]
      split_ifs <;> simp [PowerSeries.coeff_C,hi]
    rw [sigmaLaurentScale_series, sigmaLaurentD_series, hd, map_mul, he,
      sigmaLaurentD_series, sigmaLaurentScale_series]
  obtain ⟨a,b,_,e⟩ := IsFractionRing.div_surjective (PowerSeries K) z
  rw [← e, div_eq_mul_inv, map_mul, map_inv₀, Derivation.leibniz, Derivation.leibniz,
    Derivation.leibniz_inv, Derivation.leibniz_inv, hs, hs]
  simp only [smul_eq_mul, map_add, map_mul, map_neg, map_pow, map_inv₀]
  ring

set_option maxHeartbeats 2000000 in
theorem sigma_canonical_form_pull
    {K : Type*} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [DecidableEq K] [IsAlgClosed K] [IsUltrametricDist K]
    {E E' : WeierstrassCurve K} [E.IsElliptic] [E'.IsElliptic]
    [Algebra E'.toAffine.FunctionField E.toAffine.FunctionField]
    [IsScalarTower K E'.toAffine.FunctionField E.toAffine.FunctionField]
    {source target : PowerSeries K}
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)
    (hsource : SigmaFormalChart E source) (htarget : SigmaFormalChart E' target)
    (l : Kˣ)
    (pull0 : ∀ z ∈ ({traceGenericX E'.toAffine,traceGenericY E'.toAffine} :
      Set E'.toAffine.FunctionField), sigmaCanonical h1 h3 hsource 0
        (algebraMap E'.toAffine.FunctionField E.toAffine.FunctionField z) =
        sigmaLaurentScale l (sigmaCanonical h1' h3' htarget 0 z)) :
    KaehlerDifferential.map K K E'.toAffine.FunctionField E.toAffine.FunctionField
      (sigmaInvariantForm K (traceGenericX E'.toAffine) (traceGenericY E'.toAffine)) =
      (l : K) • sigmaInvariantForm K (traceGenericX E.toAffine) (traceGenericY E.toAffine) := by
  let F := sigmaCanonical h1 h3 hsource 0
  let G := sigmaCanonical h1' h3' htarget 0
  let i := algebraMap E'.toAffine.FunctionField E.toAffine.FunctionField
  let x := traceGenericX E.toAffine
  let y := traceGenericY E.toAffine
  let a := traceGenericX E'.toAffine
  let b := traceGenericY E'.toAffine
  obtain ⟨ox,oy,eq,hx,ht,_⟩ := sigmaCanonical_spec h1 h3 hsource
  obtain ⟨oa,ob,_,ha,hb,_⟩ := sigmaCanonical_spec h1' h3' htarget
  rw [equation_iff] at eq
  have gen := sigma_function_field_gen E.toAffine
  obtain ⟨δ,hδ,dx,dy⟩ := sigma_kahler_generator E F x y h1 h3 ox oy eq gen
  have hs := sigma_origin_derivatives (sigmaLaurentD K) sigmaLaurentD_series E hsource (F x) (F y) ox oy hx ht
  have ht' := sigma_origin_derivatives (sigmaLaurentD K) sigmaLaurentD_series E' htarget (G a) (G b) oa ob ha hb
  have ex : sigmaLaurentD K (F x) = F (δ x) := by rw [hs.1,dx,map_mul,map_ofNat]
  have ey : sigmaLaurentD K (F y) = F (δ y) := by
    simp only [hs.2,dy,map_add,map_mul,map_pow,map_ofNat,F.commutes]
  have pa : F (i a) = sigmaLaurentScale l (G a) := pull0 _ (Set.mem_insert _ _)
  have pb : F (i b) = sigmaLaurentScale l (G b) := pull0 _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have ed : δ (i a) = algebraMap K E.toAffine.FunctionField (l : K) * i (2*b) := by
    apply F.injective
    change F (δ (i a)) = F (algebraMap K E.toAffine.FunctionField (l : K) * i (2*b))
    rw [← sigma_derivation_extend F δ (sigmaLaurentD K) x y gen ex ey, pa,
      sigma_scale_derivative, ht'.1, map_mul F, F.commutes, map_mul i, map_mul F, pb,
      map_ofNat i, map_ofNat F, map_mul, map_ofNat]
  have bn : b ≠ 0 := by
    change (G b).order = -3 at ob
    intro h
    rw [h,map_zero,HahnSeries.order_zero] at ob
    omega
  have hn : i (2*b) ≠ 0 := by
    letI : CharZero E'.toAffine.FunctionField :=
      charZero_of_injective_algebraMap (algebraMap K E'.toAffine.FunctionField).injective
    exact (map_ne_zero_iff i i.injective).mpr (mul_ne_zero (by norm_num) bn)
  unfold sigmaInvariantForm
  rw [map_smul, KaehlerDifferential.map_D, ← algebraMap_smul E.toAffine.FunctionField,
    map_inv₀, hδ]
  change (i (2*b))⁻¹ • δ (i a) • sigmaInvariantForm K x y = _
  rw [ed, mul_smul, smul_comm, inv_smul_smul₀ hn, algebraMap_smul]
  rfl

end Q484.Signed


