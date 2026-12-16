import Q484.Curve.DiagonalOpen
import Q484.Local.DualTranslate

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
noncomputable section
variable {F R L : Type} [Field F] [CommRing R] [Algebra F R]
  [NontriviallyNormedField L] [Algebra F L]
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def basicChartPoint (x : R →ₐ[F] L) :
    Over.mk (fieldSpecMap F L) ⟶ Over.mk (chartBase F R) :=
  Over.homMk (Spec.map (CommRingCat.ofHom x.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom x.toRingHom) ≫ chartBase F R = fieldSpecMap F L
    rw [chartBase, ← Spec.map_comp, fieldSpecMap]
    apply congrArg Spec.map
    ext a
    exact x.commutes a)

theorem basicChartMem (b : R) (x : R →ₐ[F] L) (hx : x b ≠ 0) :
    (basicChartPoint x).left (⊥ : PrimeSpectrum L) ∈ PrimeSpectrum.basicOpen b := hx

theorem basicChartConst (b : R) (x : R →ₐ[F] L) (hx : x b ≠ 0) (a : R) :
    sectionValue (PrimeSpectrum.basicOpen b) (affineConst (PrimeSpectrum.basicOpen b) a)
      (basicChartPoint x).left (basicChartMem b x hx) = x a :=
  affineConst_eval x.toRingHom (PrimeSpectrum.basicOpen b) hx a

theorem basicOpenAnalytic (b : R) (x : L → R →ₐ[F] L)
    (hx : ∀ z, x z b ≠ 0) (han : ∀ a, AnalyticAt L (fun z => x z a) 0)
    (s : Γ(Spec (.of R),PrimeSpectrum.basicOpen b)) :
    AnalyticAt L (fun z => sectionValue (PrimeSpectrum.basicOpen b) s
      (basicChartPoint (x z)).left (basicChartMem b (x z) (hx z))) 0 := by
  obtain ⟨n,a,ha⟩ := principal_section_fraction b s
  have e : (fun z => sectionValue (PrimeSpectrum.basicOpen b) s
      (basicChartPoint (x z)).left (basicChartMem b (x z) (hx z))) =
      fun z => x z a / x z b ^ n := by
    funext z
    apply (eq_div_iff (pow_ne_zero n (hx z))).mpr
    rw [mul_comm]
    have h := basicChartConst b (x z) (hx z) a
    rw [ha] at h
    have hb := basicChartConst b (x z) (hx z) b
    unfold sectionValue at h hb ⊢
    rw [map_mul, map_pow, map_mul, map_pow, hb] at h
    exact h
  rw [e]
  exact (han a).div ((han b).pow n) (pow_ne_zero n (hx 0))

end
end Q484.Curve
