import Q484.Crystal.TraceTriangular

namespace Q484.Crystal

open WeierstrassCurve

variable {L U : Type*} [Field L] [Field U] [Algebra L U]

theorem trace_shear (W : WeierstrassCurve L) [W.IsElliptic] (a b c d e f g : L)
    (ha : a ≠ 0) (hd : d ≠ 0) (t X Y : U)
    (hx : X = algebraMap L U a*t^2 + algebraMap L U b*t + algebraMap L U c)
    (hy : Y = algebraMap L U d*t^3 + algebraMap L U e*t^2 + algebraMap L U f*t +
      algebraMap L U g)
    (h : Y^2 + algebraMap L U W.a₁*X*Y + algebraMap L U W.a₃*Y =
      X^3 + algebraMap L U W.a₂*X^2 + algebraMap L U W.a₄*X + algebraMap L U W.a₆) :
    ∃ (k l m n : L) (Z : U) (V : WeierstrassCurve L) (_ : V.IsElliptic),
      k ≠ 0 ∧ Z = Y - algebraMap L U l * X ∧
      Z = t * (algebraMap L U k * X + algebraMap L U m) + algebraMap L U n ∧
      Z^2 + algebraMap L U V.a₁*X*Z + algebraMap L U V.a₃*Z =
        X^3 + algebraMap L U V.a₂*X^2 + algebraMap L U V.a₄*X + algebraMap L U V.a₆ := by
  let k := d / a
  let l := (e - k*b) / a
  let m := f - k*c - l*b
  let n := g - l*c
  let Z := Y - algebraMap L U l * X
  obtain ⟨v, hv⟩ := trace_triangular W 1 0 1 (-l) 0 one_ne_zero one_ne_zero
    (by simp) X Y X Z (by simp) (by simp [Z, sub_eq_add_neg]) h
  refine ⟨k,l,m,n,Z,v • W,inferInstance,div_ne_zero hd ha,rfl,?_,hv⟩
  have hk := congrArg (algebraMap L U) (show k*a = d from div_mul_cancel₀ d ha)
  have hl := congrArg (algebraMap L U)
    (show l*a = e - k*b from div_mul_cancel₀ (e - k*b) ha)
  simp only [map_mul, map_sub] at hk hl
  unfold Z m n
  rw [hx, hy]
  simp only [map_sub, map_mul]
  linear_combination -t^3 * hk - t^2 * hl

end Q484.Crystal
