import Q484.Crystal.FrobVerschiebung
import Q484.Crystal.FrobPullDegree
import Q484.Crystal.TraceDegreeSeparable
import Q484.Crystal.TraceFinitePull
import Q484.Crystal.TraceLinearEquiv

namespace Q484.Crystal
open WeierstrassCurve

set_option maxHeartbeats 1500000 in
theorem trace_v {L : Type*} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    (S : Affine L) [S.IsElliptic] [DecidableEq S.FunctionField]
    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p] [CharP S.FunctionField p]
    [CharP (S.map (frobeniusEquiv L p).toRingHom).FunctionField p]
    [DecidableEq (S.map (frobeniusEquiv L p).toRingHom).FunctionField]
    (A : TraceAtlas S) (B : TraceAtlas (S.map (frobeniusEquiv L p).toRingHom))
    (m : S.Point →+ S.Point) (hm : ∀ P, m P = p • P)
    (ordinary : Nat.card m.ker = p)
    (mult : ∀ f : S.FunctionField →ₐ[L] S.FunctionField, tracePullEval A m f →
      letI := f.toRingHom.toAlgebra
      letI := Algebra.toModule (R := S.FunctionField) (A := S.FunctionField)
      Module.finrank S.FunctionField S.FunctionField = p^2 ∧
        ¬ Algebra.IsSeparable S.FunctionField S.FunctionField) :
    let V := S.map (frobeniusEquiv L p).toRingHom
    ∃ (π : V.toAffine.Point →+ S.Point) (pull : S.FunctionField →ₐ[L] V.FunctionField),
      Nat.card π.ker = p ∧
      (∀ Q, curvePointEquiv S (frobeniusEquiv L p) (π Q) = p • Q) ∧
      tracePullEval B π pull ∧
      (letI := pull.toRingHom.toAlgebra;
        Algebra.IsSeparable S.FunctionField V.FunctionField ∧
        Field.finSepDegree S.FunctionField V.FunctionField = Nat.card π.ker) := by
  haveI : Finite m.ker :=
    Nat.finite_of_card_ne_zero (ordinary.trans_ne (Fact.out : p.Prime).ne_zero)
  obtain ⟨π,pull,hπ,fv,ev,em⟩ := relative_verschiebung S p A B m hm
    (fun f hf => ⟨trace_finite_pull S S f,(mult f hf).2⟩)
  let F := curvePointEquiv S (frobeniusEquiv L p)
  have c := trace_kernel_comp_card F.toAddMonoidHom π F.surjective
  rw [trace_equiv_kernel,Nat.mul_one,show π.comp F.toAddMonoidHom = m from hπ,ordinary] at c
  have hc : Nat.card π.ker = p := c.symm
  haveI : Finite π.ker :=
    Nat.finite_of_card_ne_zero (hc.trans_ne (Fact.out : p.Prime).ne_zero)
  have deg := relative_frob_factor_finrank S p pull _ rfl (mult _ em).1
  exact ⟨π,pull,hc,fv,ev,trace_degree_separable p B A π pull ev (deg.trans hc.symm)⟩

end Q484.Crystal
