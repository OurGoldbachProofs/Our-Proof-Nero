import Q484.Geometry.Universal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Geometry

variable {K L : Type} [Field K] [Field L] [IsAlgClosed L]

/-- Geometric points lift along locally finite type surjections. -/
theorem lift_geometric_point {X Y : Scheme.{0}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [Surjective f] (p : Spec (.of L) ⟶ Y) :
    ∃ q : Spec (.of L) ⟶ X, q ≫ f = p := by
  have := LocallyOfFiniteType.jacobsonSpace (pullback.snd f p)
  obtain ⟨z, _⟩ := (pullback.snd f p).surjective (IsLocalRing.closedPoint L)
  obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints
    (show (Set.univ : Set (pullback f p : Scheme.{0})).Nonempty from ⟨z, trivial⟩)
    isClosed_univ.isLocallyClosed
  change IsClosed {x} at hx
  refine ⟨pointOfClosedPoint (pullback.snd f p) x hx ≫ pullback.fst f p, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, pointOfClosedPoint_comp,
    Category.id_comp]

theorem VectorExtension.project_surjective {A : AbelianVariety K}
    (E : VectorExtension A) (s : Spec (.of L) ⟶ Spec (.of K)) :
    Function.Surjective (E.project (Over.mk s)) := by
  intro x
  obtain ⟨q, hq⟩ := lift_geometric_point E.projection.left x.toMul.left
  have hw : q ≫ E.total.hom = s := by
    rw [← Over.w E.projection, ← Category.assoc, hq]
    exact Over.w x.toMul
  refine ⟨Additive.ofMul (Over.homMk q hw), ?_⟩
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  exact hq

end Q484.Geometry
