import Q484.Geometry.PolePoint
import Q484.Geometry.AmbientKernel
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.PositiveSection
open Q484.Geometry
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A} {T : Over (Spec (.of K))} (a : Γ(T.left, ⊤))
    (s : poleOpen (T := T) a ⟶ E.total)

noncomputable def liftedSection (x : Over.mk (fieldSpecMap K ℂ) ⟶ T) : E.ambientPoints ℂ :=
  if hx : sectionScalar T ℂ a x ≠ 0 then
    Additive.ofMul ((existsUnique_polePoint (T := T) a x hx).exists.choose ≫ s)
  else 0

theorem liftedSection_spec (x : Over.mk (fieldSpecMap K ℂ) ⟶ T)
    (hx : sectionScalar T ℂ a x ≠ 0) :
    ∃ y : Over.mk (fieldSpecMap K ℂ) ⟶ poleOpen (T := T) a,
      y ≫ poleInclusion (T := T) a = x ∧
        liftedSection (E := E) (T := T) a s x = Additive.ofMul (y ≫ s) := by
  let p := (existsUnique_polePoint (T := T) a x hx).exists
  exact ⟨p.choose, p.choose_spec, by rw [liftedSection, dite_eq_left hx]⟩

theorem liftedSection_eval (y : Over.mk (fieldSpecMap K ℂ) ⟶ poleOpen (T := T) a)
    (hy : sectionScalar T ℂ a (y ≫ poleInclusion (T := T) a) ≠ 0) :
    liftedSection (E := E) (T := T) a s (y ≫ poleInclusion (T := T) a) =
      Additive.ofMul (y ≫ s) := by
  obtain ⟨x, hx, he⟩ := liftedSection_spec (E := E) (T := T) a s _ hy
  rw [he, (existsUnique_polePoint (T := T) a _ hy).unique hx rfl]
end Q484.PositiveSection
