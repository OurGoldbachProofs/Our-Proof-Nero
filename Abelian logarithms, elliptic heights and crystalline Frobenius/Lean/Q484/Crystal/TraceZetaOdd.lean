import Mathlib

namespace Q484.Crystal

noncomputable def traceZetaError {L : Type*} [Field L] (X Y ζ : L → L) (z w : L) : L :=
  ζ (z+w) - ζ z - ζ w - (Y z - Y w)/(2*(X z - X w))

theorem trace_zeta_symmetric {L : Type*} [Field L] (X Y ζ : L → L) (z w : L) :
    traceZetaError X Y ζ z w = traceZetaError X Y ζ w z := by
  unfold traceZetaError
  rw [add_comm z w,show Y w - Y z = -(Y z - Y w) by ring,
    show 2*(X w - X z) = -(2*(X z - X w)) by ring,neg_div_neg_eq]
  ring

theorem trace_zeta_odd {L : Type*} [Field L] [CharZero L]
    (X Y ζ : L → L) (S : Set L) (stable : ∀ z ∈ S, -z ∈ S)
    (hx : ∀ z ∈ S, X (-z) = X z) (hy : ∀ z ∈ S, Y (-z) = -Y z)
    (hz : ∀ z, ζ (-z) = -ζ z)
    (constant : ∀ w ∈ S, ∀ z ∈ S, ∀ u ∈ S, X z ≠ X w → X u ≠ X w →
      traceZetaError X Y ζ z w = traceZetaError X Y ζ u w)
    (z w : L) (sz : z ∈ S) (sw : w ∈ S) (sep : X z ≠ X w) :
    ζ (z+w) - ζ z - ζ w = (Y z - Y w)/(2*(X z - X w)) := by
  have e : traceZetaError X Y ζ z w = traceZetaError X Y ζ (-z) (-w) := by
    calc
      _ = traceZetaError X Y ζ (-z) w :=
        constant w sw z sz (-z) (stable z sz) sep (by rwa [hx z sz])
      _ = traceZetaError X Y ζ w (-z) := trace_zeta_symmetric X Y ζ _ _
      _ = traceZetaError X Y ζ (-w) (-z) :=
        constant (-z) (stable z sz) w sw (-w) (stable w sw)
          (by rw [hx z sz]; exact sep.symm) (by rw [hx z sz,hx w sw]; exact sep.symm)
      _ = _ := trace_zeta_symmetric X Y ζ _ _
  unfold traceZetaError at e
  rw [← neg_add,hz,hz,hz,hx z sz,hx w sw,hy z sz,hy w sw,
    show -Y z - -Y w = -(Y z - Y w) by ring,neg_div] at e
  apply mul_left_cancel₀ (by norm_num : (2 : L) ≠ 0)
  linear_combination e

end Q484.Crystal
