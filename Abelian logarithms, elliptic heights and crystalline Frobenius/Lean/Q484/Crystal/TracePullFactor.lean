import Q484.Crystal.TraceAtlasFactorEval
import Q484.Crystal.TraceFormulaCompose

namespace Q484.Crystal

set_option maxHeartbeats 1200000 in
theorem TraceAtlas.pull_factor {L : Type*} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    {V S W : WeierstrassCurve.Affine L} [V.IsElliptic] [S.IsElliptic] [W.IsElliptic]
    [DecidableEq V.FunctionField] [DecidableEq S.FunctionField] [DecidableEq W.FunctionField]
    (A : TraceAtlas V) (B : TraceAtlas S) (C : TraceAtlas W)
    (π : V.Point →+ S.Point) [Finite π.ker] (surj : Function.Surjective π)
    (pull : S.FunctionField →ₐ[L] V.FunctionField)
    (degree : letI := pull.toRingHom.toAlgebra;
      Algebra.IsSeparable S.FunctionField V.FunctionField ∧
      Field.finSepDegree S.FunctionField V.FunctionField = Nat.card π.ker)
    (ev : tracePullEval A π pull)
    (φ : V.Point →+ W.Point) [Finite φ.ker] (kill : ∀ P, π P = 0 → φ P = 0)
    (f : W.FunctionField →ₐ[L] V.FunctionField) (ef : tracePullEval A φ f) :
    ∃ (δ : S.Point →+ W.Point) (ψ : W.FunctionField →ₐ[L] S.FunctionField),
      δ.comp π = φ ∧ pull.comp ψ = f ∧ tracePullEval B δ ψ := by
  obtain ⟨g,hx,hy,hg⟩ := trace_rational_pullback A B π _ _ ev
  have eq := trace_generic_ext S g pull hx hy
  subst g
  obtain ⟨k,kx,ky,hk⟩ := trace_rational_pullback A C φ _ _ ef
  have eq' := trace_generic_ext W k f kx ky
  subst k
  obtain ⟨δ,ψ,hd,hp,_⟩ := A.point_factor B C π surj pull degree hg φ kill f hk
  exact ⟨δ,ψ,hd,hp,A.factor_eval B π surj pull ev φ f ef δ ψ hd hp⟩

end Q484.Crystal
