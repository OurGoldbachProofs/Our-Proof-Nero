import Q484.JointCrystal.CurveMixedChart

namespace Q484.JointCrystal

variable {Y B R L : Type} [AddCommGroup Y] [AddCommGroup B] [CommRing R] [Field L]

theorem curve_chart_unit_difference
    (p : Y →+ B) (inc : Additive Lˣ →+ Y) (f : R →+* L)
    (exactness : ∀ y, p y = 0 → ∃ z, inc z = y)
    (e y : Y) (he : p y = p e) (read : Y → L)
    (triv : ∀ t, read (e + inc t) = (t.toMul : L))
    (unit : ∃ u : Rˣ, read y = f u) :
    ∃ t, y = e + (inc.comp (curveUnitsHom f)) t := by
  obtain ⟨t,ht⟩ := exactness (y-e) (by rw [map_sub,he,sub_self])
  have eq : e + inc t = y := by rw [ht,add_comm,sub_add_cancel]
  obtain ⟨u,hu⟩ := unit
  have h : t = curveUnitsHom f (Additive.ofMul u) := by
    apply Additive.toMul.injective
    apply Units.ext
    exact ((triv t).symm.trans (congrArg read eq)).trans hu
  exact ⟨Additive.ofMul u,by rw [h] at eq; exact eq.symm⟩

end Q484.JointCrystal
