import Q484.Signed.SigmaKahlerPull
import Q484.Signed.SigmaShortEquation

namespace Q484.Signed
open PowerSeries Filter Q484.Crystal KaehlerDifferential

set_option maxHeartbeats 1400000 in
theorem sigma_origin_pull_dx {K : Type*} [NormedField K] [CharZero K] [IsAlgClosed K]
    [IsUltrametricDist K] {E : WeierstrassCurve K} [E.IsElliptic]
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) {v : PowerSeries K} (d : SigmaFormalChart E v)
    (x y : E.toAffine.FunctionField) (l : Kˣ)
    (ny : y ≠ 0)
    (hw : sigmaInvariantForm K x y =
      (l : K) • sigmaInvariantForm K (traceGenericX E.toAffine) (traceGenericY E.toAffine)) :
    sigmaLaurentD K (sigmaCanonical h1 h3 d 0 x) =
      algebraMap K (LaurentSeries K) (l : K) * (2 * sigmaCanonical h1 h3 d 0 y) := by
  let F := sigmaCanonical h1 h3 d 0
  let a := traceGenericX E.toAffine
  let b := traceGenericY E.toAffine
  obtain ⟨ox,oy,eq,hx,ht,_⟩ := sigmaCanonical_spec h1 h3 d
  rw [WeierstrassCurve.Affine.equation_iff] at eq
  have gen := sigma_function_field_gen E.toAffine
  obtain ⟨δ,hδ,dx,dy⟩ := sigma_kahler_generator E F a b h1 h3 ox oy eq gen
  have hs := sigma_origin_derivatives (sigmaLaurentD K) sigmaLaurentD_series E d (F a) (F b) ox oy hx ht
  have ex : sigmaLaurentD K (F a) = F (δ a) := by rw [hs.1,dx,map_mul,map_ofNat]
  have ey : sigmaLaurentD K (F b) = F (δ b) := by
    simp only [hs.2,dy,map_add,map_mul,map_pow,map_ofNat,F.commutes]
  let : CharZero E.toAffine.FunctionField :=
    charZero_of_injective_algebraMap (algebraMap K E.toAffine.FunctionField).injective
  have nb : b ≠ 0 := by
    change (F b).order = -3 at oy
    intro h
    rw [h,map_zero,HahnSeries.order_zero] at oy
    omega
  have hb : 2*b ≠ 0 := mul_ne_zero (by norm_num) nb
  have hy : 2*y ≠ 0 := mul_ne_zero (by norm_num) ny
  have e := congrArg δ.liftKaehlerDifferential hw
  change δ.liftKaehlerDifferential (sigmaInvariantForm K x y) =
    δ.liftKaehlerDifferential ((l : K) • sigmaInvariantForm K a b) at e
  unfold sigmaInvariantForm at e
  rw [← algebraMap_smul E.toAffine.FunctionField (l : K), map_smul, map_smul, map_smul,
    Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D,
    dx, smul_eq_mul, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hb, mul_one] at e
  have ed : δ x = algebraMap K E.toAffine.FunctionField (l : K) * (2*y) := by
    rw [mul_comm, ← e, ← mul_assoc, mul_inv_cancel₀ hy, one_mul]
  change sigmaLaurentD K (F x) = _ 
  rw [sigma_derivation_extend F δ (sigmaLaurentD K) a b gen ex ey,ed,map_mul,F.commutes,
    map_mul,map_ofNat]

end Q484.Signed
