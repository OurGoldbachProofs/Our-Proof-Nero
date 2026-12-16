import Q484.Crystal.TraceSepCompose
import Q484.Crystal.SliceTraceSep
import Q484.Crystal.TraceVariableChange

namespace Q484.Crystal
open WeierstrassCurve Polynomial

set_option maxHeartbeats 1000000 in
theorem slice_scalar_of_trace_ordinary {k L O M D : Type*} [Field k] [Field L] [Infinite L]
    [DecidableEq L] [IsAlgClosed L] [Algebra k L]
    [Ring O] [Module.Free ℤ O] [AddCommGroup M]
    {p : ℕ} [Fact p.Prime] [CharP k p]
    (E : WeierstrassCurve k) [E.IsElliptic] (l : Fin 5)
    (h : (sliceLine E l).c₄ ^ 3 ≠ C E.j * (sliceLine E l).Δ)
    (g : k[X] →ₐ[k] L) (hg : Function.Injective g)
    (W : ℕ → WeierstrassCurve L) [∀ n, (W n).IsElliptic]
    (start : W 0 = (sliceLine E l).map g.toRingHom)
    (twist : ∀ n, (W (n+1)).j ^ p = (W n).j)
    (ordinary : ∀ n, Nat.card {x : (W n).toAffine.Point // p • x = 0} = p)
    (v : ∀ n, TraceSep (W n).toAffine (W (n+1)).toAffine p)
    (torsion : let K := (separableClosure (IntermediateField.adjoin k {(W 0).j}) L).toSubfield;
      ∀ (T : WeierstrassCurve K) [T.IsElliptic], ∀ d : ℕ, 0 < d → ¬ p ∣ d →
      ∀ Q : (T.map K.subtype).toAffine.Point, d • Q = 0 →
      ∃ P : T.toAffine.Point, traceKernelPoint T L P = Q)
    (mul : ∀ n d : ℕ, 0 < d → ¬ p ∣ d →
      ∀ [DecidableEq (W n).toAffine.FunctionField] (A : TraceAtlas (W n).toAffine),
      ∃ (m : (W n).toAffine.Point →+ (W n).toAffine.Point)
        (f : (W n).toAffine.FunctionField →ₐ[L] (W n).toAffine.FunctionField),
        (∀ P, m P = d • P) ∧ Finite m.ker ∧ Nat.card m.ker = d*d ∧ tracePullEval A m f ∧
        (letI := f.toRingHom.toAlgebra;
          Algebra.IsSeparable (W n).toAffine.FunctionField (W n).toAffine.FunctionField ∧
          Field.finSepDegree (W n).toAffine.FunctionField (W n).toAffine.FunctionField = Nat.card m.ker))
    (act : O →+* AddMonoid.End M) (t : M) (ht : ∀ z : M, ∃ a : ℤ, a • t = z)
    (compV : D → O) (compF : O → D) (fv : ∀ y, compV (compF y) = p • y)
    (factor : ∀ x : O, act x = 0 → ∃ δ, compV δ = x)
    (sep : D → Prop) (insep : ∀ δ, ¬ sep δ → ∃ y, compF y = δ)
    (degree : ∀ δ, compV δ ≠ 0 → sep δ → ∃ e : ℕ, 0 < e ∧
      TraceSep (W 1).toAffine (W 0).toAffine e)
    (x : O) : ∃ m : ℤ, x = (m : O) := by
  obtain ⟨hK,T,hT,hj⟩ := trace_separable_model k (W 0).j
  obtain ⟨e,he,hi⟩ := trace_change_of_j_eq _ (W 0) hj
  refine slice_scalar_of_trace_sep E l h g hg W start twist _ hK T (torsion T)
    (fun n _ _ H hd => trace_sep_step (ordinary n) (v n) H hd) ?_
    act t ht compV compF fv factor sep insep ?_ x
  · intro n d hd hp H
    have rev := trace_sep_reverse H (mul n d hd hp) hd
    simpa only [Nat.mul_one] using trace_sep_comp (trace_sep_equiv e he hi) rev
  · intro δ hδ hs
    obtain ⟨d,hd,H⟩ := degree δ hδ hs
    refine ⟨d,hd,?_⟩
    rw [Nat.mul_comm]
    exact trace_sep_comp (v 0) H

end Q484.Crystal
