import Q484.Crystal.SliceLine

namespace Q484.Crystal
open Polynomial WeierstrassCurve

variable {k : Type*} [Field k] (W : WeierstrassCurve k) [W.IsElliptic]

private theorem slice_zero (l : Fin 5) (hc : W.c₄ = 0)
    (h : ((sliceLine W l).c₄).eval 1 ≠ 0) :
    (sliceLine W l).c₄^3 ≠ C W.j * (sliceLine W l).Δ := by
  rw [W.j_eq_zero_iff.mpr hc,map_zero,zero_mul]
  exact pow_ne_zero _ (fun e => h (by rw [e,eval_zero]))

theorem slice_zero_two (h2 : (2 : k) = 0) (ha : W.a₁ = 0) :
    (sliceLine W 0).c₄^3 ≠ C W.j * (sliceLine W 0).Δ := by
  have h4 : (4 : k) = 0 := by rw [show (4 : k) = 2 * 2 by norm_num,h2,zero_mul]
  have h24 : (24 : k) = 0 := by rw [show (24 : k) = 2 * 12 by norm_num,h2,zero_mul]
  apply slice_zero W 0
  · simp [c₄,b₂,ha,h4,h24]
  · simp [c₄,b₂,sliceLine,ha,h4,h24]

theorem slice_zero_three (h3 : (3 : k) = 0) (ha : W.a₁ = 0) (hb : W.a₂ = 0) :
    (sliceLine W 1).c₄^3 ≠ C W.j * (sliceLine W 1).Δ := by
  have h4 : (4 : k) = 1 := by rw [show (4 : k) = 3 + 1 by norm_num,h3,zero_add]
  have h24 : (24 : k) = 0 := by rw [show (24 : k) = 3 * 8 by norm_num,h3,zero_mul]
  apply slice_zero W 1
  · simp [c₄,b₂,ha,hb,h24]
  · simp [c₄,b₂,sliceLine,ha,hb,h4,h24]

theorem slice_zero_short (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    (ha : W.a₁ = 0) (hb : W.a₂ = 0) (hd : W.a₄ = 0) :
    (sliceLine W 3).c₄^3 ≠ C W.j * (sliceLine W 3).Δ := by
  have h24 : (24 : k) ≠ 0 := by
    rw [show (24 : k) = 2^3 * 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2) h3
  apply slice_zero W 3
  · simp [c₄,b₂,b₄,ha,hb,hd]
  · simp [c₄,b₂,b₄,sliceLine,ha,hb,hd,h2,h24]

end Q484.Crystal
