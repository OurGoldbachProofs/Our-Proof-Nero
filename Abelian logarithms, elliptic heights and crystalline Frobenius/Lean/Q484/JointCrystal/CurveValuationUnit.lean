import Q484.JointCrystal.CurveClearedInverse
import Q484.Division.LocalRing

open NumberField IsDedekindDomain
namespace Q484.JointCrystal
open Q484.Division

theorem curve_local_representative {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) [v.asIdeal.IsMaximal] (x : F)
    (hx : v.valuation F x ≤ 1) :
    ∃ a : Localization.AtPrime v.asIdeal, curveFrameInclusion v.asIdeal a = x := by
  obtain ⟨u,hu,y,h⟩ := (valuation_le_one_iff_denominator v x).mp hx
  let R := Localization.AtPrime v.asIdeal
  let f := curveFrameInclusion v.asIdeal
  obtain ⟨d,hd⟩ := IsLocalization.map_units R (⟨u,hu⟩ : v.asIdeal.primeCompl)
  have hd' : (d : R) = algebraMap (𝓞 F) R u := hd
  have he : f (algebraMap (𝓞 F) R y) = f d * x := by
    rw [hd',f.commutes,f.commutes,h]
  refine ⟨(↑d⁻¹ : R) * algebraMap (𝓞 F) R y,?_⟩
  change f _ = _
  rw [map_mul,he,← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]

theorem curve_local_valuation_unit {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) [v.asIdeal.IsMaximal] (x : F) (hx : x ≠ 0)
    (h : v.valuation F x ≤ 1) (hi : v.valuation F x⁻¹ ≤ 1) :
    ∃ u : (Localization.AtPrime v.asIdeal)ˣ, x = curveFrameInclusion v.asIdeal u := by
  obtain ⟨a,ha⟩ := curve_local_representative v x h
  obtain ⟨b,hb⟩ := curve_local_representative v x⁻¹ hi
  refine curve_unit_of_cleared_inverse (curveFrameInclusion v.asIdeal).toRingHom
    (curve_inclusion_injective v.asIdeal) x hx 1 isUnit_one ⟨a,b,?_,?_⟩
  · rw [map_one,one_mul]
    exact ha
  · rw [map_one,one_mul]
    exact hb

end Q484.JointCrystal
