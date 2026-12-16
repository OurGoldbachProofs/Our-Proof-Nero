import Q484.Crystal.TraceOriginPole
import Q484.Crystal.TraceFormulaCompose
import Q484.Crystal.TraceScaledOrder
import Q484.Crystal.TraceParameterIndex
import Q484.Crystal.TraceAffineConstant
import Q484.Crystal.TraceConstant

namespace Q484.Crystal
open WeierstrassCurve.Affine

variable {L : Type*} [Field L] [DecidableEq L]
    {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]
    [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]

theorem trace_global_constant (A : TraceAtlas V) (z : V.FunctionField)
    (reg : ∀ P, 0 ≤ (A.F P z).order) : ∃ b : L, z = algebraMap L V.FunctionField b := by
  apply trace_affine_constant V (A.F 0) (traceGenericX V) (traceGenericY V) A.ox A.oy
    ((equation_iff ..).mp (trace_generic_nonsingular V).1) z (reg 0)
  intro m hm
  obtain ⟨P,hr,ho,hv⟩ := A.affine m hm
  exact trace_local_denominator _ m (A.F P) hr ho hv z (reg P)

set_option maxHeartbeats 900000 in
theorem trace_surjective [IsAlgClosed L] [Infinite L]
    (A : TraceAtlas V) (B : TraceAtlas W) (φ : V.Point →+ W.Point) [Finite φ.ker]
    (pull : W.FunctionField →ₐ[L] V.FunctionField) (eval : tracePullEval A φ pull) :
    Function.Surjective φ := by
  obtain ⟨ψ,hx,hy,hom⟩ := trace_rational_pullback A B φ _ _ eval
  have he := trace_generic_ext W ψ pull hx hy
  subst ψ
  have pole := trace_origin_pole A B φ pull hom eval
  let f := (A.F 0).comp pull
  obtain ⟨n,hn,ox,oy,_⟩ := trace_parameter_index W f (traceGenericX W) (traceGenericY W)
    ((equation_iff ..).mp (trace_generic_nonsingular W).1) pole
  have ord := trace_scaled_order W f (B.F 0) n hn ox oy B.ox B.oy
  intro Q
  by_contra miss
  have away (R : W.Point) (h : R ≠ 0) : 0 ≤ (B.F R (traceGenericX W)).order := by
    cases R with
    | zero => exact (h rfl).elim
    | some x y hp => exact trace_expansion_regular _ _ (B.expansion x y hp).1
  have reg (P : V.Point) : 0 ≤ (A.F P (pull (B.τ (-Q) (traceGenericX W)))).order := by
    have ht := A.translate 0 P (pull (B.τ (-Q) (traceGenericX W)))
    rw [zero_add, hom] at ht
    rw [← ht]
    change 0 ≤ (f (B.τ (φ P) (B.τ (-Q) (traceGenericX W)))).order
    rw [ord, B.translate, zero_add, B.translate, ← sub_eq_add_neg]
    exact mul_nonneg hn.le (away _ (sub_ne_zero.mpr (fun e => miss ⟨P,e⟩)))
  obtain ⟨b,hb⟩ := trace_global_constant A _ reg
  apply trace_ne_constant (B.F 0) B.ox b
  apply (B.τ (-Q)).injective
  apply pull.injective
  change pull (B.τ (-Q) (traceGenericX W)) = pull (B.τ (-Q) (algebraMap L W.FunctionField b))
  rw [(B.τ (-Q)).commutes, pull.commutes]
  exact hb

end Q484.Crystal

