import Q484.Geometry.PoleFactor
import Q484.PositiveSection.Lift

open CategoryTheory AlgebraicGeometry Q484.PositiveSection
namespace Q484.Geometry.VectorExtension

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {T : Over (Spec (.of K))}

theorem poleAgreement (a : Γ(T.left, ⊤)) (f : T ⟶ A.variety) (U : A.variety.left.Opens)
    (hU : T.left.basicOpen a ≤ f.left ⁻¹ᵁ U) (s : U.toScheme ⟶ E.total.left)
    (hs : s ≫ E.projection.left = U.ι) (x : Over.mk (fieldSpecMap K ℂ) ⟶ T)
    (hx : sectionScalar T ℂ a x ≠ 0) (y : Spec (.of ℂ) ⟶ U.toScheme)
    (hy : y ≫ U.ι = x.left ≫ f.left) :
    (liftedSection (E := E) (T := T) a (E.poleSection a f U hU s hs) x).toMul.left =
      y ≫ s := by
  obtain ⟨z, hz, he⟩ := liftedSection_spec (E := E) (T := T) a
    (E.poleSection a f U hU s hs) x hx
  have hz' : z.left ≫ (T.left.basicOpen a).ι = x.left :=
    congrArg (fun w : Over.mk (fieldSpecMap K ℂ) ⟶ T => w.left) hz
  have hf : z.left ≫ poleFactor a f U hU = y := by
    apply (cancel_mono U.ι).mp
    rw [Category.assoc, poleFactor_fac, ← Category.assoc, hz', hy]
  rw [he]
  change z.left ≫ (E.poleSection a f U hU s hs).left = y ≫ s
  rw [E.poleSection_left, ← Category.assoc, hf]

end Q484.Geometry.VectorExtension
