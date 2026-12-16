import Q484.JointCrystal.CurveFrameInclusion

open NumberField
namespace Q484.JointCrystal

theorem curve_unit_of_cleared_inverse {R L : Type} [CommRing R] [Field L]
    (f : R →+* L) (hf : Function.Injective f)
    (z : L) (hz : z ≠ 0) (d : R) (hd : IsUnit d)
    (h : ∃ a b : R, f a = f d * z ∧ f b = f d * z⁻¹) :
    ∃ u : Rˣ, z = f u := by
  obtain ⟨u,rfl⟩ := hd
  obtain ⟨a,b,ha,hb⟩ := h
  have e (c : R) (x : L) (hc : f c = f u * x) : f ((↑u⁻¹ : R) * c) = x := by
    rw [map_mul,hc,← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]
  have eq : ((↑u⁻¹ : R) * a) * ((↑u⁻¹ : R) * b) = 1 := by
    apply hf
    rw [map_mul,e a z ha,e b z⁻¹ hb,mul_inv_cancel₀ hz,map_one]
  exact ⟨⟨_,_,eq,(mul_comm _ _).trans eq⟩,(e a z ha).symm⟩

theorem curve_inclusion_injective {F : Type} [Field F] [NumberField F]
    (w : Ideal (𝓞 F)) [w.IsMaximal] :
    Function.Injective (curveFrameInclusion w) := by
  let R := Localization.AtPrime w
  let f := curveFrameInclusion w
  have zero (x : R) (hx : f x = 0) : x = 0 := by
    obtain ⟨⟨a,d⟩,he⟩ := IsLocalization.surj w.primeCompl x
    change x * algebraMap (𝓞 F) R d.val = algebraMap (𝓞 F) R a at he
    have h := congrArg f he
    rw [map_mul,hx,zero_mul,f.commutes] at h
    have ha : a = 0 := RingOfIntegers.ext h.symm
    rw [ha,map_zero] at he
    exact (IsLocalization.map_units R d).mul_right_cancel
      (he.trans (zero_mul _).symm)
  intro x y h
  exact sub_eq_zero.mp (zero (x-y) (by rw [map_sub,sub_eq_zero]; exact h))

end Q484.JointCrystal

