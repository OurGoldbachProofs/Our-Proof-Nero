import Q484.Spread.Fpqc
import Q484.Spread.Points

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.Spread.Model
open Q484.Geometry

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {X : Over (Spec (.of F))} {Y : Over (Spec (.of K))}
  (M : Model X Y)

theorem factor (E : IntermediateField F K) {Z : Over (Spec (.of E))}
    (N : Model X Z) : ∃ R : Model Z Y, R.proj ≫ N.proj = M.proj := by
  have ht : fieldSpecMap E K ≫ fieldSpecMap F E = fieldSpecMap F K := by
    unfold fieldSpecMap
    rw [← Spec.map_comp]
    rfl
  have h : M.proj ≫ X.hom = (Y.hom ≫ fieldSpecMap E K) ≫ fieldSpecMap F E := by
    rw [M.comm, Category.assoc, ht]
  let p := N.cartesian.lift _ _ h
  have h₁ : p ≫ N.proj = M.proj := N.cartesian.lift_fst _ _ h
  have h₂ : p ≫ Z.hom = Y.hom ≫ fieldSpecMap E K := N.cartesian.lift_snd _ _ h
  have hp : IsPullback p Y.hom Z.hom (fieldSpecMap E K) := by
    apply IsPullback.of_right _ h₂ N.cartesian
    rw [h₁, ht]
    exact M.cartesian
  refine ⟨⟨hp.isoPullback, hp.isoPullback_hom_snd⟩, ?_⟩
  change (hp.isoPullback.hom ≫ pullback.fst _ _) ≫ N.proj = M.proj
  rw [hp.isoPullback_hom_fst, h₁]

include M in
theorem finite_marking [Algebra.IsAlgebraic F K] [LocallyOfFiniteType X.hom]
    {α : Type*} [Finite α] (x : α → (fieldSource K ⟶ Y))
    (D : IntermediateField F K) [FiniteDimensional F D] :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧ D ≤ E ∧
      ∀ {Z : Over (Spec (.of E))} (N : Model X Z),
        ∃ (R : Model Z Y) (y : α → (fieldSource E ⟶ Z)),
          R.proj ≫ N.proj = M.proj ∧
          ∀ i, (x i).left ≫ R.proj = fieldSpecMap E K ≫ (y i).left := by
  obtain ⟨E, he, hD, q, hq⟩ := exists_finite_points X.hom
    (fun i => (M.down (x i)).left) (fun i => Over.w (M.down (x i))) D
  refine ⟨E, he, hD, ?_⟩
  intro Z N
  obtain ⟨R, hR⟩ := M.factor E N
  let y (i : α) := N.up (Over.homMk (q i) (hq i).1)
  refine ⟨R, y, hR, fun i => ?_⟩
  apply N.cartesian.hom_ext
  · have hy : (y i).left ≫ N.proj = q i := N.up_proj _
    rw [Category.assoc, hR, Category.assoc, hy, (hq i).2]
    rfl
  · rw [Category.assoc, R.comm, ← Category.assoc, Over.w,
      Category.assoc, Over.w]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

end Q484.Spread.Model

