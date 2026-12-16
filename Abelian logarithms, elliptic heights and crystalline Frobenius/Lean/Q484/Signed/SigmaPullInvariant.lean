import Q484.Signed.SigmaTranslationDX
import Q484.Signed.SigmaTranslationFixed
import Q484.Signed.SigmaLaurentConstant
import Q484.Signed.SigmaRationalNonconstant
import Q484.Signed.SigmaPullDYGeneral
import Q484.Signed.SigmaScaledExtension
import Q484.Signed.SigmaOriginPullDX

namespace Q484.Signed
open Q484.Crystal Filter PowerSeries WeierstrassCurve.Affine KaehlerDifferential

set_option maxHeartbeats 4000000 in
theorem sigma_pull_invariant {K : Type*} [NormedField K] [CharZero K] [IsAlgClosed K]
    [DecidableEq K] [IsUltrametricDist K]
    {E E' : WeierstrassCurve K} [E.IsElliptic] [E'.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] [DecidableEq E'.toAffine.FunctionField]
    (f : E.toAffine.Point →+ E'.toAffine.Point) [Finite f.ker]
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)
    {v w : PowerSeries K} (d : SigmaFormalChart E v) (d' : SigmaFormalChart E' w)
    (A : TraceAtlas E.toAffine) (x y : E.toAffine.FunctionField)
    (ev : ∀ᶠ P in cofinite, (A.F P x).coeff 0 = affineCoords E'.toAffine (f P) false ∧
      (A.F P y).coeff 0 = affineCoords E'.toAffine (f P) true) :
    ∃ l : Kˣ, sigmaInvariantForm K x y =
      (l : K) • sigmaInvariantForm K (traceGenericX E.toAffine) (traceGenericY E.toAffine) := by
  haveI : Infinite E.toAffine.Point := infinite_affine_points E.toAffine
  letI : CharZero E.toAffine.FunctionField :=
    charZero_of_injective_algebraMap (algebraMap K E.toAffine.FunctionField).injective
  obtain ⟨B⟩ := trace_atlas E'.toAffine
  obtain ⟨pull,ex,ey,tr⟩ := trace_rational_pullback A B f x y ev
  obtain ⟨nx,ny⟩ := sigma_rational_nonconstant f h1' h3' A x y ev
  obtain ⟨ox,oy,eq,_⟩ := sigmaCanonical_spec h1 h3 d
  obtain ⟨ox',oy',eq',_⟩ := sigmaCanonical_spec h1' h3' d'
  rw [equation_iff] at eq eq'
  obtain ⟨δ,hδ,dx,dy⟩ := sigma_kahler_generator E (sigmaCanonical h1 h3 d 0)
    _ _ h1 h3 ox oy eq (sigma_function_field_gen E.toAffine)
  obtain ⟨δ',_,dx',dy'⟩ := sigma_kahler_generator E' (sigmaCanonical h1' h3' d' 0)
    _ _ h1' h3' ox' oy' eq' (sigma_function_field_gen E'.toAffine)
  let r := δ x / (2*y)
  have nz : 2*y ≠ 0 := mul_ne_zero (by norm_num) ny
  have hx : δ x = r * (2*y) := (div_mul_cancel₀ _ nz).symm
  have he := sigma_short_rational A f x y (AlgHom.id K _) h1' h3' ev
  have hy := sigma_pull_dy_general E' δ r x y ny he hx
  have ext (z : E'.toAffine.FunctionField) : δ (pull z) = r * pull (δ' z) := by
    refine sigma_scaled_extension pull δ' δ r (traceGenericX E'.toAffine) (traceGenericY E'.toAffine) (sigma_function_field_gen E'.toAffine) ?_ ?_ z
    · rw [dx',map_mul,map_ofNat,ex,ey,hx]
    · simp only [dy',map_add,map_mul,map_pow,map_ofNat,pull.commutes,ex,ey,hy]
  have inv (P : E.toAffine.Point) : A.τ P r = r := by
    have t := sigma_translation_deriv E A δ h1 h3 dx dy P x
    have s := sigma_translation_deriv E' B δ' h1' h3' dx' dy' (f P) (traceGenericX E'.toAffine)
    rw [dx',map_mul,map_ofNat] at s
    have a : δ (A.τ P x) = r * A.τ P (2*y) := by
      rw [← ex,← ey,tr,ext,s,map_mul,map_ofNat,map_mul,map_ofNat,tr]
    apply mul_right_cancel₀ ((map_ne_zero (A.τ P)).mpr nz)
    rw [← map_mul,← hx,← t,a]
  obtain ⟨l,hl⟩ := sigma_translation_fixed A r inv
  have ne : l ≠ 0 := by
    intro h
    rw [hl,h,map_zero,zero_mul] at hx
    obtain ⟨c,hc⟩ := sigma_function_constant h1 h3 d δ dx dy x hx
    exact nx c hc
  refine ⟨Units.mk0 l ne,?_⟩
  change (2*y)⁻¹ • D K E.toAffine.FunctionField x =
    l • sigmaInvariantForm K (traceGenericX E.toAffine) (traceGenericY E.toAffine)
  rw [hδ,hx,smul_smul,mul_left_comm,inv_mul_cancel₀ nz,mul_one,hl,algebraMap_smul]

end Q484.Signed
