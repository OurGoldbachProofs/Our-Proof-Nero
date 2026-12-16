import Q484.Crystal.TraceFree
import Q484.Crystal.TraceChordPoint
import Q484.Crystal.TraceConstant

namespace Q484.Crystal
open WeierstrassCurve WeierstrassCurve.Affine
variable {L U : Type*} [Field L] [Field U] [Algebra L U]

def traceAffineShift {H : Type*} [Group H] [DecidableEq U] [MulSemiringAction H U]
    (K : Subfield L) (E : WeierstrassCurve.Affine U) (u v : U) (hp : E.Nonsingular u v)
    (a : H) : Prop :=
  ∃ i j : L, i ∈ K ∧ j ∈ K ∧
    ∃ (hq : E.Nonsingular (algebraMap L U i) (algebraMap L U j))
      (hr : E.Nonsingular (a • u) (a • v)),
      Point.some u v hp + Point.some (algebraMap L U i) (algebraMap L U j) hq =
        Point.some (a • u) (a • v) hr

theorem trace_affine_shift {H : Type*} [Group H] [DecidableEq U] [MulSemiringAction H U]
    (K : Subfield L) (E : WeierstrassCurve.Affine U) (f : U →ₐ[L] LaurentSeries L)
    (u v : U) (hp : E.Nonsingular u v) (ou : (f u).order = -2)
    (shift : ∀ a : H, a ≠ 1 → traceAffineShift K E u v hp a) :
    ∀ a : H, a ≠ 1 → ∃ i j : L, i ∈ K ∧ j ∈ K ∧
      chordEquations E u v (algebraMap L U i) (algebraMap L U j) (a • u) (a • v) := by
  intro a ha
  obtain ⟨i,j,hi,hj,hq,hr,e⟩ := shift a ha
  refine ⟨i,j,hi,hj,?_⟩
  have hc := trace_chord_point (Point.some u v hp)
    (Point.some (algebraMap L U i) (algebraMap L U j) hq)
    (by simp [affineOpen]) (by simp [affineOpen]) (trace_ne_constant f ou i)
  rw [e] at hc
  exact hc

variable [Infinite L]

theorem trace_free_affine {H : Type*} [DecidableEq U] [Group H] [Fintype H]
    [MulSemiringAction H U] [SMulCommClass H L U]
    (K : Subfield L) (W : WeierstrassCurve L) [W.IsElliptic]
    (f : U →ₐ[L] LaurentSeries L) (R : Subalgebra L U)

    (regular : ∀ z ∈ R, (∀ a : H, a • z = z) →
      (∀ i : ℤ, i < 0 → (f z).coeff i = 0) → ∃ b : L, z = algebraMap L U b)
    (V : WeierstrassCurve L) (x y u v : U)
    (hx : x ∈ invariantPart H R.toSubmodule) (hy : y ∈ invariantPart H R.toSubmodule)
    (hu : ∀ a : H, a • u ∈ R) (hv : ∀ a : H, a • v ∈ R)
    (ox : (f x).order = -2) (oy : (f y).order = -3)
    (ou : (f u).order = -2) (ov : (f v).order = -3)
    (h : y^2 + algebraMap L U W.a₁*x*y + algebraMap L U W.a₃*y =
      x^3 + algebraMap L U W.a₂*x^2 + algebraMap L U W.a₄*x + algebraMap L U W.a₆)
    (src : v^2 + algebraMap L U V.a₁*u*v + algebraMap L U V.a₃*v =
      u^3 + algebraMap L U V.a₂*u^2 + algebraMap L U V.a₄*u + algebraMap L U V.a₆)

    (h₁ : V.a₁ ∈ K) (h₂ : V.a₂ ∈ K) (h₃ : V.a₃ ∈ K)
    (cu : ∀ n, (f u).coeff n ∈ K) (cv : ∀ n, (f v).coeff n ∈ K)
    (hp : (V.map (algebraMap L U)).toAffine.Nonsingular u v)
    (shift : ∀ a : H, a ≠ 1 →
      traceAffineShift K (V.map (algebraMap L U)) u v hp a) :
    ∃ (T : WeierstrassCurve K) (_ : T.IsElliptic) (e : VariableChange L),
      e • T.map (algebraMap K L) = W :=
  trace_free_quotient K W f R regular V x y u v hx hy hu hv ox oy ou ov h src h₁ h₂ h₃ cu cv
    (trace_affine_shift K _ f u v hp ou shift)

end Q484.Crystal
