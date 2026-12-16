import Q484.Geometry.OrbitDense
import Q484.Geometry.AbelianTopology

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski
set_option backward.isDefEq.respectTransparency false

private theorem closedLiftRange {S : Scheme.{0}} {X Y Z : Over S}
    (i : X ⟶ Z) [IsClosedImmersion i.left] (g : Y ⟶ Z)
    [AlgebraicGeometry.IsReduced Y.left]
    (h : Set.range g.left ⊆ Set.range i.left) :
    ∃ j : Y ⟶ X, j ≫ i = g := by
  have hk : i.left.ker ≤ g.left.ker := by
    rw [← map_bot g.left, le_map_iff_comap_le, le_bot_iff,
      ← support_eq_top_iff, support_comap, ← top_le_iff]
    intro y _
    exact i.left.range_subset_ker_support (h ⟨y, rfl⟩)
  let j := IsClosedImmersion.lift i.left g.left hk
  have hj : j ≫ i.left = g.left := IsClosedImmersion.lift_fac _ _ _
  have hw : j ≫ X.hom = Y.hom := by
    rw [← Over.w i, ← Category.assoc, hj, Over.w g]
  exact ⟨Over.homMk j hw, Over.OverMorphism.ext hj⟩

variable {K : Type} [Field K]

theorem closedLift [IsAlgClosed K] {X Y Z : Over (Spec (.of K))}
    (i : X ⟶ Z) [IsClosedImmersion i.left] (g : Y ⟶ Z)
    [AlgebraicGeometry.IsReduced Y.left] [LocallyOfFiniteType Y.hom]
    (h : ∀ y : fieldSource K ⟶ Y, ∃ x : fieldSource K ⟶ X, x ≫ i = y ≫ g) :
    ∃ j : Y ⟶ X, j ≫ i = g := by
  apply closedLiftRange i g
  rintro _ ⟨y, rfl⟩
  have hc := (Scheme.Hom.isClosedEmbedding i.left).isClosed_range.preimage g.left.continuous
  refine (closure_minimal ?_ hc) (denseRange_pointSupport Y y)
  rintro _ ⟨p, rfl⟩
  obtain ⟨q,hq⟩ := h p
  exact ⟨pointSupport X q, congrArg (pointSupport Z) hq⟩

private theorem reducedClosed {Z : Scheme.{0}} (W : Closeds Z) :
    AlgebraicGeometry.IsReduced (vanishingIdeal W).subscheme := by
  rw [AlgebraicGeometry.IsReduced.iff_of_openCover _
    (vanishingIdeal W).subschemeCover.openCover]
  intro U
  change Z.affineOpens at U
  change AlgebraicGeometry.IsReduced (Spec (.of (Γ(Z, U.1) ⧸ (vanishingIdeal W).ideal U)))
  apply (AlgebraicGeometry.affine_isReduced_iff _).mpr
  apply (Ideal.isRadical_iff_quotient_reduced _).mp
  rw [vanishingIdeal_ideal]
  exact PrimeSpectrum.isRadical_vanishingIdeal _

theorem closedRealization (A : AbelianVariety K) (H : AddSubgroup A.points)
    (hH : IsClosed (H : Set A.points)) :
    ∃ (X : Over (Spec (.of K))) (i : X ⟶ A.variety), IsClosedImmersion i.left ∧
      AlgebraicGeometry.IsReduced X.left ∧
      ∀ x : A.points, x ∈ H ↔ ∃ y : fieldSource K ⟶ X, y ≫ i = x.toMul := by
  have hi : Topology.IsInducing (fun x : A.points => pointSupport A.variety x.toMul) := ⟨rfl⟩
  obtain ⟨W, hW, he⟩ := hi.isClosed_iff.mp hH
  let I := vanishingIdeal (X := A.variety.left) ⟨W,hW⟩
  let X := Over.mk (I.subschemeι ≫ A.variety.hom)
  let i : X ⟶ A.variety := Over.homMk I.subschemeι rfl
  have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have hr : Set.range i.left = W := I.range_subschemeι
  refine ⟨X, i, inferInstance, reducedClosed ⟨W,hW⟩, ?_⟩
  intro x
  have hx : x ∈ H ↔ pointSupport A.variety x.toMul ∈ Set.range i.left := by
    rw [hr]
    exact (Set.ext_iff.mp he x).symm
  rw [hx]
  constructor
  · intro h
    have : AlgebraicGeometry.IsReduced (fieldSource K).left := by
      change AlgebraicGeometry.IsReduced (Spec (.of K))
      exact (AlgebraicGeometry.affine_isReduced_iff _).mpr (inferInstanceAs (_root_.IsReduced K))
    apply closedLiftRange i x.toMul
    rintro _ ⟨p, rfl⟩
    have hp : p = (⊥ : PrimeSpectrum K) := @Subsingleton.elim (PrimeSpectrum K) inferInstance p ⊥
    rw [hp]
    exact h
  · rintro ⟨y,hy⟩
    rw [← hy]
    exact ⟨pointSupport X y, rfl⟩

end Q484.Rank
