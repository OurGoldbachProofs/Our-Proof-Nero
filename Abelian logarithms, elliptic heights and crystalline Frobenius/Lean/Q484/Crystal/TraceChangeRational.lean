import Q484.Crystal.TraceChangePoint
import Q484.Crystal.TraceGeometricLaws

namespace Q484.Crystal
open Filter MvPolynomial WeierstrassCurve
noncomputable section

variable {L : Type*} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
  (W : WeierstrassCurve L) [W.IsElliptic] (v : VariableChange L)

def traceChangeHom : W.toAffine.Point →+ (v • W).toAffine.Point where
  toFun := traceChangePoint W v
  map_zero' := rfl
  map_add' := trace_change_add W v

theorem trace_change_hom_rational : TraceRationalMap (traceChangeHom W v) := by
  refine ⟨fun b => if b then
      C ((↑(v.u⁻¹) : L)^3) * (X true - C v.s * (X false - C v.r) - C v.t)
    else C ((↑(v.u⁻¹) : L)^2) * (X false - C v.r), fun _ => 1, ?_⟩
  filter_upwards [show ∀ᶠ p : W.toAffine.Point in cofinite, p ≠ 0 from
    eventually_cofinite.mpr (by simp)] with p hp
  intro b
  rw [map_one, div_one]
  refine ⟨one_ne_zero, ?_⟩
  cases p with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, map_mul, map_sub,
      eval_C, eval_X] <;> rfl

variable (E : WeierstrassCurve L)

def traceChangeTo (h : v • W = E) : W.toAffine.Point →+ E.toAffine.Point :=
  h ▸ traceChangeHom W v

theorem trace_change_to_rational (h : v • W = E) :
    TraceRationalMap (traceChangeTo W v E h) := by
  subst E
  exact trace_change_hom_rational W v

end
end Q484.Crystal
