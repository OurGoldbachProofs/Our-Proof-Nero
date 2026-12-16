import Q484.Signed.SigmaAnalyticChart

namespace Q484.Height
open WeierstrassCurve Q484.Signed

variable (W : WeierstrassCurve.Affine ℤ)

/-- Completion of the square keeps the original x-coordinate. -/
def bernardiCurve : WeierstrassCurve.Affine ℚ :=
  ⟨0, (W.b₂ : ℚ) / 4, 0, (W.b₄ : ℚ) / 2, (W.b₆ : ℚ) / 4⟩

theorem bernardi_complete_square (x y : ℚ) :
    (W.map (Int.castRingHom ℚ)).Equation x y ↔
      (bernardiCurve W).Equation x (y + ((W.a₁ : ℚ)*x + W.a₃)/2) := by
  rw [Affine.equation_iff, Affine.equation_iff]
  simp only [bernardiCurve, WeierstrassCurve.map, Int.coe_castRingHom,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  push_cast
  constructor <;> intro h <;> linear_combination h

theorem bernardi_chart_exists :
    ∃ P, Nonempty (SigmaFormalChart (bernardiCurve W) P) := by
  let E := bernardiCurve W
  obtain ⟨t,w,ht,hw,dt,dw⟩ := sigma_chart_ode_exists E
  have he := sigma_ode_equation E t w ht hw dt dw
  obtain ⟨⟨u,hu,hu',hu0⟩,hw'⟩ := sigma_ode_parity E.a₂ E.a₄ E.a₆ t w ht hw
    (by rw [dt]; simp only [map_mul,map_ofNat]; ring)
    (by rw [dw]; simp only [map_mul,map_ofNat]; ring)
  obtain ⟨v,_,hv⟩ := sigma_ode_regular E rfl rfl hu hu0 hu' hw hw' he
  exact ⟨v,⟨⟨t,w,ht,hw,dt,he,hv⟩⟩⟩

theorem bernardi_chart_base_change (K : Type*) [NormedField K] [CharZero K]
    [IsUltrametricDist K] :
    ∃ P, Nonempty (SigmaFormalChart ((bernardiCurve W).map (algebraMap ℚ K)) P) :=
  sigma_formal_chart_exists _ (by simp [bernardiCurve, WeierstrassCurve.map])
    (by simp [bernardiCurve, WeierstrassCurve.map])

end Q484.Height

