import Q484.Crystal.TraceSlice
import Q484.Crystal.TraceRatAdd
import Q484.Crystal.TraceRatComp

namespace Q484.Crystal
open WeierstrassCurve Polynomial
variable {L : Type*} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]

def traceEndRing (V : Affine L) [V.IsElliptic] : Subring (AddMonoid.End V.Point) where
  carrier := {φ | TraceRationalMap φ}
  zero_mem' := trace_rational_zero V
  one_mem' := trace_rational_one V
  neg_mem' := fun {φ} h => trace_rational_neg φ h (trace_two_surjective_auto V)
  add_mem' := fun {φ ψ} h k => trace_rational_add φ ψ h k (trace_two_surjective_auto V)
  mul_mem' := fun {φ ψ} h k => trace_rational_comp φ ψ h k (trace_two_surjective_auto V)

theorem trace_end_ring_image (V : Affine L) [V.IsElliptic] (φ : AddMonoid.End V.Point) :
    TraceRationalMap φ ↔ ∃ z, (traceEndRing V).subtype z = φ := by
  constructor
  · exact fun h => ⟨⟨φ,h⟩,rfl⟩
  · rintro ⟨z,rfl⟩
    exact z.property

set_option maxHeartbeats 1600000 in
theorem slice_rational_scalar {k : Type*} [Field k] [Algebra k L]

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

    [Module.Free ℤ (traceEndRing E.toAffine)]
    (φ : AddMonoid.End E.toAffine.Point) (hφ : TraceRationalMap φ) :
    ∃ m : ℤ, φ = (m : AddMonoid.End E.toAffine.Point) := by
  let R := traceEndRing E.toAffine
  obtain ⟨m,hm⟩ := slice_scalar_of_geometric_laws p D l h g hg E start bad mult self
    torsion fiber R.subtype (fun _ _ e => Subtype.ext e) (trace_end_ring_image E.toAffine)
    ⟨φ,hφ⟩
  exact ⟨m,(congrArg R.subtype hm).trans (map_intCast R.subtype m)⟩

end Q484.Crystal
