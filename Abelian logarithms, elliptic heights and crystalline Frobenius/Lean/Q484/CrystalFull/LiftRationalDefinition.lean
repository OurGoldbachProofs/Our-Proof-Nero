import Q484.CrystalFull.LiftRational
import Q484.CrystalFull.LiftFiniteDefinition

namespace Q484.CrystalFull
open Q484.Crystal Filter

theorem rational_of_graph {k : Type*} [Field k] [DecidableEq k]
    (C : WeierstrassCurve k) [C.IsElliptic] (a : AddMonoid.End C.toAffine.Point)
    (T : Bool × Bool → MvPolynomial Bool k) (h : represents C T a) :
    TraceRationalMap a := by
  refine ⟨fun j => T (false,j),fun j => T (true,j),?_⟩
  unfold represents at h
  filter_upwards [h] with x hx
  exact fun j => ⟨hx.2.1 j,(hx.2.2.2 j).symm⟩

/-- Obtain the finite field from the geometric maps themselves. -/
theorem common_finite_field_of_rational_maps
    {p : ℕ} [Fact p.Prime] {k I : Type*} [Field k] [DecidableEq k]
    [IsAlgClosed k] [Infinite k] [Algebra (ZMod p) k]
    [Algebra.IsAlgebraic (ZMod p) k] [Finite I]
    (C : I → WeierstrassCurve k) [∀ i, (C i).IsElliptic]
    (α : ∀ i, AddMonoid.End (C i).toAffine.Point)
    (rat : ∀ i, TraceRationalMap (α i)) (nz : ∀ i, α i ≠ 0) :
    ∃ F : IntermediateField (ZMod p) k, Finite F ∧
      ∀ i, ∃ (V : WeierstrassCurve F) (U : Bool × Bool → MvPolynomial Bool F),
        V.IsElliptic ∧ V.map (algebraMap F k) = C i ∧
          represents (C i) (MvPolynomial.map (algebraMap F k) ∘ U) (α i) :=
  finite_definition_of_marked_graphs (p := p) C α
    (fun i => graph_of_nonzero_rational (C i) (α i) (rat i) (nz i))

end Q484.CrystalFull

