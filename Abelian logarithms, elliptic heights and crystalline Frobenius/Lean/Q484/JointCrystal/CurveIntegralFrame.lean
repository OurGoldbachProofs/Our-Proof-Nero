import Q484.JointCrystal.CurveFrameLift

namespace Q484.JointCrystal

variable {L Y B R D E : Type} [Field L] [AddCommGroup Y] [AddCommGroup B]
    [CommRing R] [AddCommGroup D] [AddCommGroup E]

theorem curve_integral_frame_ratio
    {F : Type} [Field F] [Algebra F L] (ι : R →+* F) (N : ℕ)
    (p : Y →+ B) (inc : Additive Lˣ →+ Y)
    (integralBase : D →+ E) (integralInc : Additive Rˣ →+ D)
    (exactness : ∀ x, integralBase x = 0 → ∃ u, integralInc u = x)
    (generic : D →+ Y) (baseChange : E →+ B) (separated : Function.Injective baseChange)
    (comm : ∀ x, baseChange (integralBase x) = p (generic x))
    (torus : ∀ u, generic (integralInc u) =
      inc (Additive.ofMul (Units.map ((algebraMap F L).comp ι).toMonoidHom u.toMul)))
    (e mark : D) (ha : N • p (generic e) = p (generic mark)) :
    ∃ (r : Additive Lˣ) (u : Rˣ), generic mark = N • generic e + inc r ∧
      algebraMap F L (ι ((LinearEquiv.refl R R) 1)) * (r.toMul : L) = algebraMap F L (ι u) := by
  have hz : integralBase (mark - N • e) = 0 := by
    apply separated
    rw [map_sub,map_nsmul,map_sub,map_nsmul,comm,comm,ha,sub_self,map_zero]
  obtain ⟨u,hu⟩ := exactness _ hz
  refine ⟨Additive.ofMul (Units.map ((algebraMap F L).comp ι).toMonoidHom u.toMul),u.toMul,?_,?_⟩
  · rw [← torus,hu,map_sub,map_nsmul,add_comm,sub_add_cancel]
  · change algebraMap F L (ι 1) * algebraMap F L (ι (u.toMul : R)) = _
    rw [map_one,map_one,one_mul]

end Q484.JointCrystal
