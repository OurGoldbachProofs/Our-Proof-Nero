import Mathlib

namespace Q484.Crystal
open WeierstrassCurve
variable {L U : Type*} [Field L] [CommRing U] [Algebra L U]

private theorem trace_change_equation (W : WeierstrassCurve L) (v : VariableChange L)
    (x y X Y : U)
    (hx : X = algebraMap L U (↑(v.u⁻¹) : L)^2 * (x - algebraMap L U v.r))
    (hy : Y = algebraMap L U (↑(v.u⁻¹) : L)^3 *
      (y - algebraMap L U v.s * (x - algebraMap L U v.r) - algebraMap L U v.t))
    (h : y^2 + algebraMap L U W.a₁*x*y + algebraMap L U W.a₃*y =
      x^3 + algebraMap L U W.a₂*x^2 + algebraMap L U W.a₄*x + algebraMap L U W.a₆) :
    Y^2 + algebraMap L U (v • W).a₁*X*Y + algebraMap L U (v • W).a₃*Y =
      X^3 + algebraMap L U (v • W).a₂*X^2 + algebraMap L U (v • W).a₄*X +
        algebraMap L U (v • W).a₆ := by
  rw [hx,hy,variableChange_def]
  simp only [map_mul,map_add,map_sub,map_pow,map_ofNat]
  linear_combination (algebraMap L U (↑(v.u⁻¹) : L))^6 * h

theorem trace_triangular (W : WeierstrassCurve L) (a b c d e : L)
    (ha : a ≠ 0) (hc : c ≠ 0) (hca : c^2 = a^3) (x y X Y : U)
    (hx : X = algebraMap L U a*x + algebraMap L U b)
    (hy : Y = algebraMap L U c*y + algebraMap L U d*x + algebraMap L U e)
    (h : y^2 + algebraMap L U W.a₁*x*y + algebraMap L U W.a₃*y =
      x^3 + algebraMap L U W.a₂*x^2 + algebraMap L U W.a₄*x + algebraMap L U W.a₆) :
    ∃ v : VariableChange L,
      Y^2 + algebraMap L U (v • W).a₁*X*Y + algebraMap L U (v • W).a₃*Y =
        X^3 + algebraMap L U (v • W).a₂*X^2 + algebraMap L U (v • W).a₄*X +
          algebraMap L U (v • W).a₆ := by
  let u := Units.mk0 (c/a) (div_ne_zero hc ha)
  let v : VariableChange L := ⟨u⁻¹,-b/a,-d/c,(d*b/a-e)/c⟩
  have hu : (↑(v.u⁻¹) : L) = c/a := by simp [v,u]
  have sq : (c/a)^2 = a := by rw [div_pow,hca]; field_simp
  have cb : (c/a)^3 = c := by rw [pow_succ,sq]; field_simp
  have r : a*v.r = -b := by dsimp [v]; field_simp
  have s : c*v.s = -d := by dsimp [v]; field_simp
  have t : c*v.s*v.r - c*v.t = e := by rw [s]; dsimp [v]; field_simp; ring
  refine ⟨v,trace_change_equation W v x y X Y ?_ ?_ h⟩
  · rw [hx,hu,← map_pow,sq,mul_sub,← map_mul,r,map_neg,sub_neg_eq_add]
  · rw [hy,hu,← map_pow,cb]
    have hs := congrArg (algebraMap L U) s
    have ht := congrArg (algebraMap L U) t
    simp only [map_mul,map_sub,map_neg] at hs ht
    linear_combination x * hs - ht

end Q484.Crystal
