import Q484.Crystal.EndIso
import Q484.Katz.CM

namespace Q484.Katz
open CategoryTheory

variable {C : Type*} [Category C] [Preadditive C] [CategoryTheory.Linear ℚ C]

/-- A dual isogeny divided by the degree is the inverse in the rational
category. -/
noncomputable def rationalIso {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X)
    (d : ℚ) (hd : d ≠ 0) (fg : f ≫ g = d • 𝟙 X) (gf : g ≫ f = d • 𝟙 Y) :
    X ≅ Y where
  hom := f
  inv := d⁻¹ • g
  hom_inv_id := by rw [Linear.comp_smul, fg, inv_smul_smul₀ hd]
  inv_hom_id := by rw [Linear.smul_comp, gf, inv_smul_smul₀ hd]

theorem exceptional_pair {X Y : C} {A B : Type*} [Field A] [Field B]
    [Algebra ℚ A] [Algebra ℚ B] (gauss : End X ≃ₐ[ℚ] A)
    (eisenstein : End Y ≃ₐ[ℚ] B)
    (i : A) (hi : i ^ 2 = -1) (w : B) (hw : w ^ 2 = -3)
    (span : ∀ x : B, ∃ a b : ℚ, x = algebraMap ℚ B a + algebraMap ℚ B b * w)
    (f : X ⟶ Y) (g : Y ⟶ X) (d : ℚ) (hd : d ≠ 0)
    (fg : f ≫ g = d • 𝟙 X) (gf : g ≫ f = d • 𝟙 Y) : False := by
  have e := Q484.Crystal.endIso (rationalIso f g d hd fg gf)
  exact (gaussian_eisenstein_not_isomorphic i hi w hw span).false
    ((gauss.symm.trans e).trans eisenstein)

end Q484.Katz
