import Q484.Local.GraphClosure
import Q484.Rank.GeometricEnds

namespace Q484.Spread
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section

variable {X Y S : Scheme.{0}} (a : X ⟶ S) (b : Y ⟶ S) [IsSeparated b]

def graphArrow (f : X ⟶ Y) (hf : f ≫ b = a) : X ⟶ pullback a b :=
  pullback.lift (𝟙 X) f ((Category.id_comp a).trans hf.symm)

def closedGraph (f : X ⟶ Y) (hf : f ≫ b = a) : Closeds ↥(pullback a b : Scheme) :=
  ⟨Set.range (graphArrow a b f hf), by
    subst a
    exact (Scheme.Hom.isClosedEmbedding
      (pullback.lift (𝟙 X) f (Category.id_comp (f ≫ b)))).isClosed_range⟩

theorem graph_eval {T : Scheme.{0}} [IsReduced T] (p : T ⟶ X)
    (f g : X ⟶ Y) (hf : f ≫ b = a) (hg : g ≫ b = a)
    (h : closedGraph a b f hf = closedGraph a b g hg) :
    p ≫ f = p ≫ g := by
  subst a
  have hr : Set.range (graphArrow (f ≫ b) b g hg) =
      Set.range (graphArrow (f ≫ b) b f rfl) :=
    congrArg (fun Z => (Z : Closeds ↥(pullback (f ≫ b) b : Scheme)).carrier) h.symm
  have he := Q484.Local.graph_range_eq f b (p ≫ graphArrow (f ≫ b) b g hg)
    (by
      intro z hz
      obtain ⟨t, rfl⟩ := hz
      apply hr.subset
      exact ⟨p t, rfl⟩)
  simpa only [graphArrow, Category.assoc, pullback.lift_fst_assoc,
    pullback.lift_snd, Category.id_comp] using he

theorem geometric_count_of_closed (A : AbelianVariety ℚ) (K : Type)
    [Field K] [CharZero K]
    [Countable (Closeds ↥(pullback (baseOver A K).hom A.variety.hom : Scheme))] :
    Countable (geometricEndomorphisms A K) := by
  classical
  have rep (s : geometricEndomorphisms A K) :
      ∃ u : schemePoints A.variety (baseOver A K),
      ∀ x : A.pointsOver K, s.val x = restrictPoints A.variety (baseSection A K x) u :=
    s.property
  choose u hu using rep
  apply Function.Injective.countable (f := fun s =>
    closedGraph (baseOver A K).hom A.variety.hom (u s).toMul.left (Over.w (u s).toMul))
  intro s t h
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  refine (hu s x).trans (Eq.trans ?_ (hu t x).symm)
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  exact graph_eval (baseOver A K).hom A.variety.hom (baseLift A K x)
    (u s).toMul.left (u t).toMul.left (Over.w (u s).toMul) (Over.w (u t).toMul) h

end
end Q484.Spread
