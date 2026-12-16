import Q484.Crystal.FrobPullEval
import Q484.Crystal.TraceAtlasFactorEval

namespace Q484.Crystal
open WeierstrassCurve

variable {k : Type*} [Field k] [DecidableEq k] (W : Affine k)
    [W.IsElliptic] [DecidableEq W.FunctionField]
    (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP W.FunctionField p]

set_option maxHeartbeats 900000 in
theorem relative_frob_factor_eval
    [DecidableEq (W.map (frobeniusEquiv k p).toRingHom).FunctionField]
    (A : TraceAtlas W) (B : TraceAtlas (W.map (frobeniusEquiv k p).toRingHom))
    {V : Affine k} [V.IsElliptic] (φ : W.Point →+ V.Point)
    (f : V.FunctionField →ₐ[k] W.FunctionField) (ev : tracePullEval A φ f)
    (fin : letI := f.toRingHom.toAlgebra; Module.Finite V.FunctionField W.FunctionField)
    (insep : letI := f.toRingHom.toAlgebra; ¬ Algebra.IsSeparable V.FunctionField W.FunctionField) :
    ∃ δ : (W.map (frobeniusEquiv k p).toRingHom).toAffine.Point →+ V.Point,
    ∃ ψ : V.FunctionField →ₐ[k] (W.map (frobeniusEquiv k p).toRingHom).FunctionField,
      δ.comp (curvePointEquiv W (frobeniusEquiv k p)).toAddMonoidHom = φ ∧
      (relativeFrobPull W p).comp ψ = f ∧ tracePullEval B δ ψ := by
  let e := curvePointEquiv W (frobeniusEquiv k p)
  let δ := φ.comp e.symm.toAddMonoidHom
  have hd : δ.comp e.toAddMonoidHom = φ := by
    ext x
    exact congrArg φ (e.symm_apply_apply x)
  have hs : Subsingleton e.toAddMonoidHom.ker := by
    constructor
    intro a b
    exact Subtype.ext (e.injective ((show e a.val = 0 from a.property).trans
      (show e b.val = 0 from b.property).symm))
  obtain ⟨ψ,hψ,_⟩ := relative_frob_pull_factor W p f fin insep
  exact ⟨δ,ψ,hd,hψ,A.factor_eval B e.toAddMonoidHom e.surjective
    (relativeFrobPull W p) (relative_frob_pull_eval W p A) φ f ev δ ψ hd hψ⟩

end Q484.Crystal
