import Q484.Signed.SigmaCoordinate
import Q484.Crystal.TracePairPrincipal

namespace Q484.Signed
open Q484.Crystal WeierstrassCurve.Affine
open scoped Polynomial

variable {K U : Type*} [Field K] [IsAlgClosed K] [Field U] [Algebra K U]

set_option maxHeartbeats 800000 in
theorem sigma_coordinate_dedekind (V : WeierstrassCurve.Affine K) [V.IsElliptic]
    (F : U →ₐ[K] LaurentSeries K) (u w : U) (ou : (F u).order = -2)
    (src : w^2 + algebraMap K U V.a₁*u*w + algebraMap K U V.a₃*w =
      u^3 + algebraMap K U V.a₂*u^2 + algebraMap K U V.a₄*u + algebraMap K U V.a₆) :
    IsDedekindDomain V.CoordinateRing ∧ IsDedekindDomain (Algebra.adjoin K ({u,w} : Set U)) := by
  classical
  let R := Algebra.adjoin K ({u,w} : Set U)
  let x : R := ⟨u, Algebra.subset_adjoin (by simp)⟩
  let y : R := ⟨w, Algebra.subset_adjoin (by simp)⟩
  obtain ⟨e, _, _⟩ := sigma_coordinate_equiv V F u w ou src
  have hfg : R.FG := by
    refine ⟨{u,w}, ?_⟩
    simp [R]
  letI : Algebra.FiniteType K R := R.fg_iff_finiteType.mp hfg
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  letI : Algebra.IsIntegral K[X] V.CoordinateRing :=
    AdjoinRoot.isIntegral_of_monic monic_polynomial
  letI : Ring.DimensionLEOne V.CoordinateRing :=
    Ring.DimensionLEOne.of_isIntegral K[X] V.CoordinateRing
  letI : Ring.DimensionLEOne R := Ring.DimensionLEOne.of_ringEquiv e.symm.toRingEquiv
  have hd : IsDedekindDomain R := by
    refine isDedekindDomain_iff_isDiscreteValuationRing_atPrime.2 ⟨inferInstance, ?_⟩
    intro m hm hprime
    have hmax := hprime.isMaximal hm
    obtain ⟨g,hg,hp⟩ := trace_affine_support V R x y rfl src m hmax
    have hker : m = RingHom.ker g := Ideal.ext hg
    obtain ⟨a,b,he,hab⟩ := trace_secant V x y g (Subtype.ext src) hp
    apply ((IsDiscreteValuationRing.TFAE (Localization.AtPrime m)
      (IsLocalization.AtPrime.not_isField R hm (Localization.AtPrime m))).out 5 1).mp
    apply trace_pair_principal (S := Localization.AtPrime m) m _ _
      (hker.trans (trace_maximal_pair R x y rfl g))
    exact ⟨a,b,he,by simpa only [hg] using hab⟩
  refine ⟨?_, hd⟩
  letI : IsNoetherianRing V.CoordinateRing := isNoetherianRing_of_ringEquiv _ e.symm.toRingEquiv
  letI : IsIntegrallyClosed V.CoordinateRing := IsIntegrallyClosed.of_equiv e.symm.toRingEquiv
  exact (isDedekindDomain_iff V.CoordinateRing (FractionRing V.CoordinateRing)).mpr
    ⟨inferInstance, inferInstance, inferInstance,
      fun {_} => (isIntegrallyClosed_iff (FractionRing V.CoordinateRing)).mp inferInstance⟩

end Q484.Signed
