import Q484.Crystal.TraceTwoAuto
import Q484.Crystal.TraceMultiplyInsep
import Q484.Crystal.TraceOrdinaryFinite
import Q484.Crystal.SliceScalarChart

namespace Q484.Crystal
open WeierstrassCurve Polynomial

set_option maxHeartbeats 1600000 in
theorem slice_scalar_of_geometric_laws {k L O : Type*} [Field k] [Field L] [Algebra k L]
    [DecidableEq L] [IsAlgClosed L] [Infinite L] [Ring O] [Module.Free ℤ O]
    (p : ℕ) [Fact p.Prime] [CharP k p] [CharP L p] [PerfectRing L p]
    (D : WeierstrassCurve k) [D.IsElliptic] (l : Fin 5)
    (h : (sliceLine D l).c₄ ^ 3 ≠ C D.j * (sliceLine D l).Δ)
    (g : k[X] →ₐ[k] L) (hg : Function.Injective g)
    (E : WeierstrassCurve L) [E.IsElliptic] (start : E = (sliceLine D l).map g.toRingHom)
    (bad : ∃ B : Set L, B.Finite ∧ ∀ (W : WeierstrassCurve L) [W.IsElliptic],
      Nat.card {x : W.toAffine.Point // p • x = 0} ≠ p → W.j ∈ B)
    (mult : ∀ n, TraceMultiplyDegree p (inverseTwists p E n).toAffine)
    (self : ∀ n, TraceFiberLaw (inverseTwists p E n).toAffine (inverseTwists p E n).toAffine)
    (torsion : let K := (separableClosure (IntermediateField.adjoin k {E.j}) L).toSubfield;
      ∀ (T : WeierstrassCurve K) [T.IsElliptic], ∀ d : ℕ, 0 < d → ¬ p ∣ d →
      ∀ Q : (T.map K.subtype).toAffine.Point, d • Q = 0 →
      ∃ P : T.toAffine.Point, traceKernelPoint T L P = Q)
    (fiber : TraceFiberLaw (inverseTwists p E 1).toAffine E.toAffine)
    (ρ : O →+* AddMonoid.End E.toAffine.Point)
    (faithful : Function.Injective ρ)
    (image : ∀ φ : E.toAffine.Point →+ E.toAffine.Point, TraceRationalMap φ ↔ ∃ z, ρ z = φ)
    (x : O) : ∃ m : ℤ, x = (m : O) := by
  have hj : Transcendental k E.j := by
    haveI := slice_elliptic D l g hg
    have e : E.j = ((sliceLine D l).map g.toRingHom).j :=
      j_eq_of_change _ _ 1 (by rw [one_smul,start])
    rw [e]
    exact slice_generic_any D l h g hg
  have ordinary := trace_ordinary_finite p bad E hj
  exact trace_geometric_scalar p E hj ordinary
    (fun n => trace_multiply_insep p _ (trace_ordinary_transport p E ordinary n) (self n) (mult n))
    torsion fiber ρ
    (trace_end_law_of_rational_auto ρ faithful image) x
end Q484.Crystal
