import Q484.Crystal.TraceSepEval
import Q484.Crystal.TraceFormulaExists
import Q484.Crystal.TraceAtlasFactorEval
import Q484.Crystal.TraceDegreeComp
import Q484.Crystal.TraceFiniteSeparable

namespace Q484.Crystal
open WeierstrassCurve.Affine
variable {L : Type*} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    {V S W : WeierstrassCurve.Affine L} [V.IsElliptic] [S.IsElliptic] [W.IsElliptic]
    [DecidableEq V.FunctionField] [DecidableEq S.FunctionField] [DecidableEq W.FunctionField]

theorem trace_sep_of_eval (A : TraceAtlas V) (φ : V.Point →+ W.Point)
    (f : W.FunctionField →ₐ[L] V.FunctionField) (ev : tracePullEval A φ f)
    (degree : letI := f.toRingHom.toAlgebra;
      Algebra.IsSeparable W.FunctionField V.FunctionField ∧
      Field.finSepDegree W.FunctionField V.FunctionField = Nat.card φ.ker) :
    TraceSep V W (Nat.card φ.ker) := by
  haveI := trace_finite_kernel_of_degree V φ f degree
  obtain ⟨P,Q,generic,formula⟩ := trace_formula_exists A φ f ev
  exact .mk φ rfl f degree.1 (trace_fiber_witness φ f degree.2) P Q generic formula

theorem trace_pull_translate (A : TraceAtlas V) (B : TraceAtlas W)
    (φ : V.Point →+ W.Point) [Finite φ.ker] (f : W.FunctionField →ₐ[L] V.FunctionField)
    (ev : tracePullEval A φ f) : ∀ P z, A.τ P (f z) = f (B.τ (φ P) z) := by
  obtain ⟨g,hx,hy,hom⟩ := trace_rational_pullback A B φ _ _ ev
  have he := trace_generic_ext W g f hx hy
  subst g
  exact hom

set_option maxHeartbeats 1000000 in
theorem trace_sep_factor (A : TraceAtlas V) (B : TraceAtlas S) (C : TraceAtlas W)
    (π : V.Point →+ S.Point) [Finite π.ker] (surj : Function.Surjective π)
    (pull : S.FunctionField →ₐ[L] V.FunctionField) (ev : tracePullEval A π pull)
    (degree : letI := pull.toRingHom.toAlgebra;
      Algebra.IsSeparable S.FunctionField V.FunctionField ∧
      Field.finSepDegree S.FunctionField V.FunctionField = Nat.card π.ker)
    (φ : V.Point →+ W.Point) [Finite φ.ker] (kill : ∀ P, π P = 0 → φ P = 0)
    (f : W.FunctionField →ₐ[L] V.FunctionField) (ef : tracePullEval A φ f)
    (df : letI := f.toRingHom.toAlgebra;
      Algebra.IsSeparable W.FunctionField V.FunctionField ∧
      Field.finSepDegree W.FunctionField V.FunctionField = Nat.card φ.ker) :
    TraceSep S W (Nat.card φ.ker / Nat.card π.ker) := by
  obtain ⟨δ,ψ,hd,hp,_⟩ := A.point_factor B C π surj pull degree
    (trace_pull_translate A B π pull ev) φ kill f (trace_pull_translate A C φ f ef)
  have e := A.factor_eval B π surj pull ev φ f ef δ ψ hd hp
  subst φ
  subst f
  obtain ⟨d,h⟩ := trace_degree_factor π δ surj pull ψ degree df Nat.card_pos.ne'
  rw [← h]
  exact trace_sep_of_eval B δ ψ e d

end Q484.Crystal
