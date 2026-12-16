import Q484.Curve.StollSchemeDimension
import Q484.Curve.GGKUniform
import Q484.Curve.StollRank

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank TopologicalSpace Module MvPolynomial
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski

variable {k : Type} [Field k] [IsAlgClosed k]

theorem stoll_points_t1 (Y : AbelianVariety k) : T1Space Y.points := by
  let s := fun y : Y.points => pointSupport Y.variety y.toMul
  have h : Topology.IsInducing s := ⟨rfl⟩
  have hi : Function.Injective s := fun _ _ he =>
    Additive.toMul.injective (stoll_support_injective Y.variety he)
  constructor
  intro y
  have hc : s y ∈ closedPoints Y.variety.left := by
    rw [← stoll_support_range Y.variety]
    exact ⟨y.toMul,rfl⟩
  have e : s ⁻¹' {s y} = {y} := by ext z; exact hi.eq_iff
  rw [← e]
  exact IsClosed.preimage h.continuous hc

variable (X : Over (Spec (.of k))) [IsProper X.hom]

theorem stoll_points_irreducible [IrreducibleSpace X.left] :
    IrreducibleSpace (fieldSource k ⟶ X) := by
  have hj := LocallyOfFiniteType.jacobsonSpace X.hom
  have hs : Topology.IsInducing (pointSupport X) := ⟨rfl⟩
  have hr : IsIrreducible (Set.range (pointSupport X)) := by
    rw [stoll_support_range X, ← isIrreducible_iff_closure, closure_closedPoints]
    exact IrreducibleSpace.isIrreducible_univ X.left
  rw [irreducibleSpace_def]
  obtain ⟨_,x,rfl⟩ := hr.nonempty
  refine ⟨⟨x,trivial⟩, ?_⟩
  intro U V hu hv
  obtain ⟨S,hS,rfl⟩ := hs.isOpen_iff.mp hu
  obtain ⟨T,hT,rfl⟩ := hs.isOpen_iff.mp hv
  rintro ⟨a,_,ha⟩ ⟨b,_,hb⟩
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := hr.2 S T hS hT ⟨_,⟨a,rfl⟩,ha⟩ ⟨_,⟨b,rfl⟩,hb⟩
  exact ⟨z,trivial,hz⟩

theorem stoll_points_closed (Y : AbelianVariety k) (g : X ⟶ Y.variety) :
    IsClosed (Set.range (stollCurvePoints X Y g)) := by
  have hj := LocallyOfFiniteType.jacobsonSpace X.hom
  have : IsProper (g.left ≫ Y.variety.hom) := by rw [Over.w]; infer_instance
  have : IsProper g.left := IsProper.of_comp g.left Y.variety.hom
  let s := fun y : Y.points => pointSupport Y.variety y.toMul
  have hs : Topology.IsInducing s := ⟨rfl⟩
  suffices Set.range (stollCurvePoints X Y g) = s ⁻¹' Set.range g.left by
    rw [this]
    exact g.left.isClosedMap.isClosed_range.preimage hs.continuous
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨pointSupport X x,rfl⟩
  · rintro ⟨a,ha⟩
    have hc : IsClosed {s y} := by
      change s y ∈ closedPoints Y.variety.left
      rw [← stoll_support_range Y.variety]
      exact ⟨y.toMul,rfl⟩
    have hn : (g.left ⁻¹' {s y}).Nonempty := ⟨a,ha⟩
    obtain ⟨z,hz,hcl⟩ := nonempty_inter_closedPoints hn
      (hc.preimage g.left.continuous).isLocallyClosed
    obtain ⟨x,rfl⟩ := exists_point_of_closed X z hcl
    exact ⟨x,Additive.toMul.injective (stoll_support_injective Y.variety hz)⟩

end Q484.Curve
