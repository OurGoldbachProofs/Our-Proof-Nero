import Q484.Crystal.TraceSepCompose
import Q484.Crystal.TraceVariableChange
import Q484.Crystal.TraceMultiply

namespace Q484.Crystal
open WeierstrassCurve
universe k₀ l₀

set_option maxHeartbeats 1000000 in
theorem trace_no_sep {k : Type k₀} {L : Type l₀} [Field k] [Field L] [Infinite L]
    [DecidableEq L] [IsAlgClosed L] [Algebra k L]
    {p : ℕ} [Fact p.Prime] [CharP k p]
    (W : ℕ → WeierstrassCurve L) [∀ n, (W n).IsElliptic]
    (hj : Transcendental k (W 0).j)
    (twist : ∀ n, (W (n+1)).j ^ p = (W n).j)
    (ordinary : ∀ n, Nat.card {x : (W n).toAffine.Point // p • x = 0} = p)
    (v : ∀ n, TraceSep (W n).toAffine (W (n+1)).toAffine p)
    (torsion : let K := (separableClosure (IntermediateField.adjoin k {(W 0).j}) L).toSubfield;
      ∀ (T : WeierstrassCurve K) [T.IsElliptic], ∀ d : ℕ, 0 < d → ¬ p ∣ d →
      ∀ Q : (T.map K.subtype).toAffine.Point, d • Q = 0 →
      ∃ P : T.toAffine.Point, traceKernelPoint T L P = Q)
    (mul : ∀ n d : ℕ, 0 < d → ¬ p ∣ d →
      ∀ [DecidableEq (W n).toAffine.FunctionField] (A : TraceAtlas (W n).toAffine),
      ∀ (m : (W n).toAffine.Point →+ (W n).toAffine.Point),
        (∀ P, m P = d • P) → Nat.card m.ker = d*d ∧
        ∀ (f : (W n).toAffine.FunctionField →ₐ[L] (W n).toAffine.FunctionField), tracePullEval A m f →
        (letI := f.toRingHom.toAlgebra;
          Algebra.IsSeparable (W n).toAffine.FunctionField (W n).toAffine.FunctionField ∧
          Field.finSepDegree (W n).toAffine.FunctionField (W n).toAffine.FunctionField = Nat.card m.ker))
    (d : ℕ) (hd : 0 < d) : ¬ TraceSep (W 1).toAffine (W 0).toAffine d := by
  intro h
  have h₀ : TraceSep (W 0).toAffine (W 0).toAffine (p*d) := by
    rw [Nat.mul_comm]
    exact trace_sep_comp (v 0) h
  obtain ⟨a,r,ha,hr,_,hp,hs⟩ := verschiebung_degree (Fact.out : p.Prime)
    (fun n => TraceSep (W n).toAffine (W 0).toAffine)
    (fun n _ _ H Hdiv => trace_sep_step (ordinary n) (v n) H Hdiv)
    (Nat.mul_pos (Fact.out : p.Prime).pos hd) h₀ (dvd_mul_right p d)
  obtain ⟨hK,T,hT,hjT⟩ := trace_separable_model k (W 0).j
  obtain ⟨e,he,hi⟩ := trace_change_of_j_eq _ (W 0) hjT
  have rev : TraceSep (W 0).toAffine (W a).toAffine r := by
    refine trace_sep_reverse hs ?_ hr
    intro _ A
    let m : (W a).toAffine.Point →+ (W a).toAffine.Point :=
      { toFun := fun P => r • P
        map_zero' := smul_zero r
        map_add' := fun P Q => smul_add r P Q }
    obtain ⟨hc,deg⟩ := mul a r hr hp A m (fun _ => rfl)
    haveI : Finite m.ker := Nat.finite_of_card_ne_zero
      (hc.symm ▸ (Nat.mul_pos hr hr).ne' : Nat.card m.ker ≠ 0)
    obtain ⟨f,hf⟩ := trace_multiply_eval A r m (fun _ => rfl)
    exact ⟨m,f,fun _ => rfl,inferInstance,hc,hf,deg f hf⟩
  have back := trace_sep_comp (trace_sep_equiv e he hi) rev
  rw [Nat.mul_one] at back
  have pow (n : ℕ) : (W n).j ^ (p^n) = (W 0).j := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',pow_mul,twist,ih]
  cases trace_sep_chart (W 0).j _ hK T (W a).toAffine r (torsion T r hr hp) back with
  | mk K sep F o kernel translate U V hV x y u w affine inv pole source ox oy ou ow hxy src z hP shift =>
    exact trace_isogeny_obstruction K (W a) _ hj ha (pow a) sep F o kernel translate U V hV
      x y u w affine inv pole source ox oy ou ow hxy src z hP shift

end Q484.Crystal
