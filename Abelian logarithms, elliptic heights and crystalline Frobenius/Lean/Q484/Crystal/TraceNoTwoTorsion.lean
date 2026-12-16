import Q484.Crystal.AvoidVertical

namespace Q484.Crystal
open Filter Polynomial WeierstrassCurve

theorem trace_no_two_torsion {L : Type*} [Field L] [IsAlgClosed L]
    (W : WeierstrassCurve.Affine L) [W.IsElliptic] (c : L) :
    ∀ᶠ P in (cofinite : Filter W.Point), P ≠ 0 ∧ affineCoords W P false ≠ c ∧
      2 * affineCoords W P true + W.a₁ * affineCoords W P false + W.a₃ ≠ 0 := by
  have ne : affineLinear W ≠ 0 ∨ C (2 : L) ≠ (0 : L[X]) := by
    by_contra! h
    have ht : (2 : L) = 0 := C_injective (h.2.trans (map_zero C).symm)
    have h₃ := congrArg (Polynomial.eval (0 : L)) h.1
    simp [affineLinear] at h₃
    have h₁ := congrArg (Polynomial.eval (1 : L)) h.1
    simp [affineLinear,h₃] at h₁
    have h₄ : (4 : L) = 0 := by rw [show (4 : L) = 2*2 by ring,ht,zero_mul]
    apply W.isUnit_Δ.ne_zero
    simp [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,h₁,h₃,ht,h₄]
  have bad := plane_finite_bad (affineOpen W) (affineCoords W) (affineCoords_inj W)
    _ _ (affineLinear W) (C (2 : L)) (affineLinear_degree W) (affineCubic_degree W)
    ne (affineCoords_curve W)
  filter_upwards [avoid_vertical_abscissa W c, bad.eventually_cofinite_notMem] with P hp hs
  refine ⟨hp.1,hp.2,fun e => hs ⟨hp.1,?_⟩⟩
  simp only [affineLinear,eval_add,eval_mul,eval_C,eval_X]
  linear_combination e

end Q484.Crystal
