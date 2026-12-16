import Q484.Crystal.TraceMultiplication
import Q484.Crystal.TraceNoSep

namespace Q484.Crystal
open WeierstrassCurve
variable {L : Type*} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]

theorem trace_prime_multiplier (S : Affine L) [S.IsElliptic] (mult : TraceMultiplication p S)
    [DecidableEq S.FunctionField] (A : TraceAtlas S) (d : ℕ) (hd : 0 < d) (hp : ¬ p ∣ d)
    (m : S.Point →+ S.Point) (hm : ∀ P, m P = d • P) :
    Nat.card m.ker = d*d ∧
    ∀ f : S.FunctionField →ₐ[L] S.FunctionField, tracePullEval A m f →
      (letI := f.toRingHom.toAlgebra;
       Algebra.IsSeparable S.FunctionField S.FunctionField ∧
       Field.finSepDegree S.FunctionField S.FunctionField = Nat.card m.ker) := by
  obtain ⟨hc,deg⟩ := mult A d hd m hm
  refine ⟨hc hp,?_⟩
  intro f hf
  haveI : CharP S.FunctionField p := trace_field_char p S
  haveI : Finite m.ker :=
    Nat.finite_of_card_ne_zero ((hc hp).trans_ne (Nat.mul_pos hd hd).ne')
  exact trace_degree_separable p A A m f hf ((deg f hf).1.trans ((pow_two d).trans (hc hp).symm))

set_option maxHeartbeats 1200000 in
theorem trace_ordinary_tower {k : Type*} [Field k] [CharP k p] [Algebra k L]
    (E : WeierstrassCurve L) [E.IsElliptic] (hj : Transcendental k E.j)
    (ordinary : ∀ n, Nat.card {x : (inverseTwists p E n).toAffine.Point // p • x = 0} = p)
    (mult : ∀ n, TraceMultiplication p (inverseTwists p E n).toAffine)
    (torsion : let K := (separableClosure (IntermediateField.adjoin k {E.j}) L).toSubfield;
      ∀ (T : WeierstrassCurve K) [T.IsElliptic], ∀ d : ℕ, 0 < d → ¬ p ∣ d →
      ∀ Q : (T.map K.subtype).toAffine.Point, d • Q = 0 →
      ∃ P : T.toAffine.Point, traceKernelPoint T L P = Q)
    (d : ℕ) (hd : 0 < d) : ¬ TraceSep (inverseTwists p E 1).toAffine E.toAffine d := by
  refine trace_no_sep (p := p) (k := k) (inverseTwists p E) hj (inverseTwists_j p E)
    ordinary (trace_v_tower p E ordinary mult) torsion ?_ d hd
  intro n r hr hp _ A m hm
  exact trace_prime_multiplier p _ (mult n) A r hr hp m hm

end Q484.Crystal
