import Q484.Height.BernardiChartQ
import Q484.Height.BernardiCoordinates

namespace Q484.Height
open WeierstrassCurve.Affine

theorem bernardi_square_param (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve.Affine ℤ)
    (A : (W.map (Int.castRingHom ℚ)).Point) (ha : A ≠ 0)
    (b : ℚ_[p]) (hb : b = ((bernardiY A + ((W.a₁ : ℚ)*bernardiX A + W.a₃)/2 : ℚ) : ℚ_[p]))
    (hn : b ≠ 0) :
    let E := (bernardiCurve W).map (algebraMap ℚ ℚ_[p])
    let t := -(bernardiX A : ℚ_[p])/b
    let w := -1/b
    w = t^3 + E.a₂*t^2*w + E.a₄*t*w^2 + E.a₆*w^3 := by
  obtain ⟨h,_⟩ := bernardi_coordinates _ (AddMonoidHom.id (W.map (Int.castRingHom ℚ)).Point)
    Function.injective_id A ha
  have eq := (bernardi_complete_square W (bernardiX A) (bernardiY A)).mp h.1
  rw [equation_iff] at eq
  simp only [show (bernardiCurve W).a₁ = 0 from rfl,
    show (bernardiCurve W).a₃ = 0 from rfl, zero_mul, add_zero] at eq
  have ec := congrArg (algebraMap ℚ ℚ_[p]) eq
  let E := (bernardiCurve W).map (algebraMap ℚ ℚ_[p])
  let x := (bernardiX A : ℚ_[p])
  have sq : b^2 = x^3 + E.a₂*x^2 + E.a₄*x + E.a₆ := by
    rw [hb]
    generalize bernardiY A + ((W.a₁ : ℚ)*bernardiX A + W.a₃)/2 = y at ec ⊢
    simp only [map_add, map_mul, map_pow] at ec
    exact ec
  change -1/b = (-x/b)^3 + E.a₂*(-x/b)^2*(-1/b) + E.a₄*(-x/b)*(-1/b)^2 + E.a₆*(-1/b)^3
  calc
    -1/b = b^2 * (-1/b)^3 := by field_simp <;> ring
    _ = _ := by rw [sq]; ring

end Q484.Height
