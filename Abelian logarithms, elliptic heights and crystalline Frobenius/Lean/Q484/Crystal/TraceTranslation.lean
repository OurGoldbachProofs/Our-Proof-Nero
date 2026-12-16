import Q484.Crystal.TraceChordOrder
import Q484.Crystal.TraceOrdinate

namespace Q484.Crystal

theorem trace_translation {L U H : Type*} [Field L] [Field U] [Algebra L U]
    [Group H] [MulSemiringAction H U] [SMulCommClass H L U] {K : Subfield L}
    (V : WeierstrassCurve L) (f : U →ₐ[L] LaurentSeries L) (u v : U)
    (ou : (f u).order = -2) (ov : (f v).order = -3)
    (src : v^2 + algebraMap L U V.a₁*u*v + algebraMap L U V.a₃*v =
      u^3 + algebraMap L U V.a₂*u^2 + algebraMap L U V.a₄*u + algebraMap L U V.a₆)
    (shift : ∀ a : H, a ≠ 1 → ∃ i j : L, i ∈ K ∧ j ∈ K ∧
      chordEquations (V.map (algebraMap L U)) u v (algebraMap L U i) (algebraMap L U j)
        (a • u) (a • v)) :
    ∀ a : H, a ≠ 1 → 0 ≤ (f (a • u)).order ∧ 0 ≤ (f (a • v)).order := by
  intro a ha
  obtain ⟨i,j,_,_,chord⟩ := shift a ha
  have hr := trace_chord_order V f u v i j (a • u) (a • v) ou ov src chord
  refine ⟨hr, trace_ordinate V f (a • u) (a • v) hr ?_⟩
  let g := MulSemiringAction.toRingHom H U a
  have fixed (b : L) : g (algebraMap L U b) = algebraMap L U b := by
    change a • (algebraMap L U b) = algebraMap L U b
    simpa only [Algebra.smul_def, mul_one, smul_one] using smul_comm a b (1 : U)
  have e := congrArg g src
  simp only [map_add, map_mul, map_pow, fixed] at e
  exact e

end Q484.Crystal
