import Q484.Crystal.TraceGermTranslate
import Q484.Crystal.TraceGermPullback
import Q484.Crystal.TraceRationalLift
import Q484.Crystal.InfPoints

namespace Q484.Crystal
open Filter WeierstrassCurve.Affine
variable {L : Type*} [Field L] [DecidableEq L]

private theorem trace_atlas_coeff {s : LaurentSeries L} {x : L}
    (h : traceExpansion s x) : s.coeff 0 = x := by
  obtain ⟨a,rfl,ha⟩ := h
  change (a : LaurentSeries L).coeff 0 = x
  simpa [PowerSeries.coeff_coe] using ha

theorem trace_atlas_eval {W : WeierstrassCurve.Affine L} [W.IsElliptic]
    [DecidableEq W.FunctionField] (B : TraceAtlas W) :
    ∀ᶠ P in cofinite, (B.F P (traceGenericX W)).coeff 0 = affineCoords W P false ∧
      (B.F P (traceGenericY W)).coeff 0 = affineCoords W P true := by
  filter_upwards [show ∀ᶠ P : W.Point in cofinite, P ≠ 0 from
    Filter.eventually_cofinite.mpr (by simp)] with P hp
  cases P with
  | zero => exact (hp rfl).elim
  | some a b h =>
    exact ⟨trace_atlas_coeff (B.expansion a b h).1,trace_atlas_coeff (B.expansion a b h).2⟩

set_option maxHeartbeats 600000 in
theorem trace_rational_pullback [IsAlgClosed L] [Infinite L]
    {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]
    [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]
    (A : TraceAtlas V) (B : TraceAtlas W) (φ : V.Point →+ W.Point) [Finite φ.ker]
    (x y : V.FunctionField) (eval : ∀ᶠ p in cofinite,
      (A.F p x).coeff 0 = affineCoords W (φ p) false ∧
      (A.F p y).coeff 0 = affineCoords W (φ p) true) :
    ∃ pull : W.FunctionField →ₐ[L] V.FunctionField,
      pull (traceGenericX W) = x ∧ pull (traceGenericY W) = y ∧
        ∀ p z, A.τ p (pull z) = pull (B.τ (φ p) z) := by
  have inf : Infinite V.Point := infinite_affine_points V
  have fin := trace_kernel_cofinite φ
  obtain ⟨pull,rfl,rfl⟩ := trace_rational_lift W A.F A.regular φ fin x y eval
  have h := eval.and (fin.eventually (trace_atlas_eval B))
  refine ⟨pull,rfl,rfl,trace_germ_translate A.F B.F A.τ B.τ A.translate B.translate φ pull
    A.regular (trace_germ_pullback A B φ pull ?_ ?_)⟩
  · exact h.mono fun _ hp => hp.1.1.trans hp.2.1.symm
  · exact h.mono fun _ hp => hp.1.2.trans hp.2.2.symm

end Q484.Crystal
