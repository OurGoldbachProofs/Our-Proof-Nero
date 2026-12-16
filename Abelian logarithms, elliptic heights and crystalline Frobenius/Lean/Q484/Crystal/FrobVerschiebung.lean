import Q484.Crystal.FrobFactorEval
import Q484.Crystal.TraceMultiply

namespace Q484.Crystal
open WeierstrassCurve
variable {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k] [Infinite k]

set_option maxHeartbeats 1200000 in
theorem relative_verschiebung (S : Affine k) [S.IsElliptic] [DecidableEq S.FunctionField]
    (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP S.FunctionField p]
    [DecidableEq (S.map (frobeniusEquiv k p).toRingHom).FunctionField]
    (A : TraceAtlas S) (B : TraceAtlas (S.map (frobeniusEquiv k p).toRingHom))
    (m : S.Point →+ S.Point) [Finite m.ker] (hm : ∀ P, m P = p • P)
    (h : ∀ f : S.FunctionField →ₐ[k] S.FunctionField, tracePullEval A m f →
      @Module.Finite S.FunctionField S.FunctionField _ _ f.toRingHom.toAlgebra.toModule ∧
        ¬ @Algebra.IsSeparable S.FunctionField S.FunctionField _ _ f.toRingHom.toAlgebra) :
    ∃ π : (S.map (frobeniusEquiv k p).toRingHom).toAffine.Point →+ S.Point,
    ∃ pull : S.FunctionField →ₐ[k] (S.map (frobeniusEquiv k p).toRingHom).FunctionField,
      π.comp (curvePointEquiv S (frobeniusEquiv k p)).toAddMonoidHom = m ∧
      (∀ Q, curvePointEquiv S (frobeniusEquiv k p) (π Q) = p • Q) ∧
      tracePullEval B π pull ∧ tracePullEval A m ((relativeFrobPull S p).comp pull) := by
  obtain ⟨f,ev⟩ := trace_multiply_eval A p m hm
  obtain ⟨π,pull,hπ,he,ep⟩ := relative_frob_factor_eval S p A B m f ev
    (h f ev).1 (h f ev).2
  refine ⟨π,pull,hπ,?_,ep,he.symm ▸ ev⟩
  intro Q
  obtain ⟨P,rfl⟩ := (curvePointEquiv S (frobeniusEquiv k p)).surjective Q
  have eq : π (curvePointEquiv S (frobeniusEquiv k p) P) = m P := DFunLike.congr_fun hπ P
  rw [eq,hm,map_nsmul]

end Q484.Crystal
