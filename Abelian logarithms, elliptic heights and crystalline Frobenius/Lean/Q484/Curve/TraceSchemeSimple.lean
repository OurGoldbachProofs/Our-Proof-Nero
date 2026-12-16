import Q484.Curve.TraceEndomorphisms
import Q484.Rank.BaseSimple
import Q484.Rank.SchemeChart

namespace Q484.Curve
open Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section

private abbrev GeometricField := AlgebraicClosure ℚ

theorem trace_scheme_simple (A : AbelianVariety ℚ)
    [Nontrivial (rationalEnds A GeometricField)]
    (r : rationalEnds A GeometricField →ₗ[ℚ]
      (Module.End ℚ sumZeroFive × Module.End ℚ sumZeroFive))
    (faithful : Function.Injective r) (unit : r 1 = (1,0))
    (gal : ∀ (e : rationalEnds A GeometricField)
      (σ : GeometricField ≃ₐ[ℚ] GeometricField) (x y : sumZeroFive),
      (∀ i, y.val (absoluteFive σ i) = x.val i) → ∀ i,
      (((r e).1 y).val (absoluteFive σ i) : GeometricField) +
        ((r e).2 y).val (absoluteFive σ i) * algebraicI =
        σ ((((r e).1 x).val i : GeometricField) + ((r e).2 x).val i * algebraicI))
    (reducibility :
      letI := baseTopology A GeometricField
      ∀ H : AddSubgroup (A.pointsOver GeometricField),
        IsClosed (H : Set (A.pointsOver GeometricField)) →
        IsConnected (H : Set (A.pointsOver GeometricField)) →
        (∀ σ : GeometricField ≃ₐ[ℚ] GeometricField, ∀ y ∈ H, σ • y ∈ H) →
        H ≠ ⊥ → H ≠ ⊤ →
        ∃ e : rationalEnds A GeometricField, e * e = e ∧ e ≠ 0 ∧ e ≠ 1) :
    Function.Bijective (algebraMap ℚ (rationalEnds A GeometricField)) ∧
    simpleOnGeometricSubgroups A GeometricField := by
  obtain ⟨bij,idem⟩ := trace_endomorphisms_rational r faithful unit gal
  refine ⟨bij,?_⟩
  letI := baseTopology A GeometricField
  intro H hclosed hconn hstable
  by_contra! h
  obtain ⟨e,he,hz,ho⟩ := reducibility H hclosed hconn hstable h.1 h.2
  exact (idem e he).elim hz ho

end
end Q484.Curve
