import Q484.Crystal.TraceLocal
import Q484.Crystal.TraceLeading
import Q484.Crystal.TraceOrbitExpansion

namespace Q484.Crystal
open WeierstrassCurve IntermediateField Module
variable {L U : Type*} [Field L] [Field U] [Algebra L U]

theorem leading_map (f : U →ₐ[L] LaurentSeries L)
    (W : WeierstrassCurve L) (x y : U) (ox : (f x).order = -2) (oy : (f y).order = -3)
    (h : y^2 + algebraMap L U W.a₁*x*y + algebraMap L U W.a₃*y =
      x^3 + algebraMap L U W.a₂*x^2 + algebraMap L U W.a₄*x + algebraMap L U W.a₆) :
    (f y).coeff (-3) ^ 2 = (f x).coeff (-2) ^ 3 := by
  apply trace_leading W _ _ ox oy
  simpa only [map_add,map_mul,map_pow,f.commutes] using congrArg f h
theorem trace_orbit {H : Type*} [Group H] [Fintype H]
    [MulSemiringAction H U] [SMulCommClass H L U] [FaithfulSMul H U]
    (K : Subfield L) (W : WeierstrassCurve L) [W.IsElliptic]
    (f : U →ₐ[L] LaurentSeries L) (R : Submodule L U)
    (invariant : ∀ u ∈ R, ∀ h : H, h • u = u)
    (degree : ∀ u ∈ R, (∀ i : ℤ, i < -1 → (f u).coeff i = 0) →
      (¬ ∃ b : L, u = algebraMap L U b) →
      0 < finrank (adjoin L ({u} : Set U)) U ∧
      finrank (adjoin L ({u} : Set U)) U ≤ Nat.card H)
    (genus : ∀ u : U, adjoin L ({u} : Set U) ≠
      FixedPoints.intermediateField (F := L) (E := U) H)
    (V : WeierstrassCurve L) (x y u v : U)
    (hx : x ∈ R) (hy : y ∈ R)
    (hu : ∑ a : H, a • u ∈ R) (hv : ∑ a : H, a • v ∈ R)
    (ox : (f x).order = -2) (oy : (f y).order = -3)
    (ou : (f u).order = -2) (ov : (f v).order = -3)
    (h : y^2 + algebraMap L U W.a₁*x*y + algebraMap L U W.a₃*y =
      x^3 + algebraMap L U W.a₂*x^2 + algebraMap L U W.a₄*x + algebraMap L U W.a₆)
    (src : v^2 + algebraMap L U V.a₁*u*v + algebraMap L U V.a₃*v =
      u^3 + algebraMap L U V.a₂*u^2 + algebraMap L U V.a₄*u + algebraMap L U V.a₆)
    (reg : ∀ a : H, a ≠ 1 → 0 ≤ (f (a • u)).order ∧ 0 ≤ (f (a • v)).order)
    (field : ∀ a : H, ∀ n, (f (a • u)).coeff n ∈ K ∧ (f (a • v)).coeff n ∈ K) :
    ∃ (T : WeierstrassCurve K) (_ : T.IsElliptic) (e : VariableChange L),
      e • T.map (algebraMap K L) = W := by
  obtain ⟨oX,cX,hX⟩ := trace_orbit_expansion K H f u 2 (by decide) ou
    (fun a ha => (reg a ha).1) (fun a n => (field a n).1)
  obtain ⟨oY,cY,hY⟩ := trace_orbit_expansion K H f v 3 (by decide) ov
    (fun a ha => (reg a ha).2) (fun a n => (field a n).2)
  refine trace_local K W f R invariant degree genus x y _ _ hx hy hu hv ox oy oX oY
    (leading_map f W x y ox oy h) ?_ h hX hY
  change (f (∑ a : H, a • v)).coeff (-3) = (f v).coeff (-3) at cY
  change (f (∑ a : H, a • u)).coeff (-2) = (f u).coeff (-2) at cX
  rw [cY,cX]
  exact leading_map f V u v ou ov src

end Q484.Crystal

