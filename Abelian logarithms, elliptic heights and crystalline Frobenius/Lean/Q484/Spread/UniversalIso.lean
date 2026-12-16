import Q484.Spread.GroupExtension
import Q484.Spread.LawHom
import Q484.Geometry.MonHom

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Spread
open Q484.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000

variable {K : Type} [Field K] {B C : AbelianVariety K}

/-- Change the base variety by an isomorphism, keeping the same vector kernel. -/
def transportExtension (W : VectorExtension C) (e : B.variety ≅ C.variety)
    [IsMonHom e.hom] : VectorExtension B where
  total := W.total
  projection := W.projection ≫ e.inv
  smooth := by
    have : IsIso e.inv.left := (Over.forget _).map_isIso e.inv
    rw [Over.comp_left]
    infer_instance
  onto := by
    have : IsIso e.inv.left := (Over.forget _).map_isIso e.inv
    rw [Over.comp_left]
    infer_instance
  degree := W.degree
  kernel := W.kernel
  natural := W.natural
  faithful := W.faithful
  additive := by
    have : IsMonHom W.projection := isMonHom_of_additive W.projection W.additive
    exact fun _ x y => MonObj.mul_comp x.toMul y.toMul (W.projection ≫ e.inv)
  exactness := by
    intro T x
    refine Iff.trans ?_ (W.exactness T x)
    change (x.toMul ≫ W.projection ≫ e.inv = 1) ↔ (x.toMul ≫ W.projection = 1)
    rw [← Category.assoc, ← cancel_mono e.inv, MonObj.one_comp]

/-- Initiality depends on the commutative square of group schemes alone. -/
theorem universal_of_iso {V : VectorExtension B} {D : VectorExtension C}
    (e : B.variety ≅ C.variety) (t : V.total ≅ D.total)
    [IsMonHom e.hom] [IsMonHom t.hom]
    (h : t.hom ≫ D.projection = V.projection ≫ e.hom) (hv : V.universal) :
    D.universal := by
  intro W
  obtain ⟨f, ⟨hf, ha⟩, hu⟩ := hv (transportExtension W e)
  change f ≫ W.projection ≫ e.inv = V.projection at hf
  have hp : f ≫ W.projection = V.projection ≫ e.hom := by
    rw [← hf, Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id]
  have : IsMonHom f := isMonHom_of_additive f ha
  refine ⟨t.inv ≫ f, ⟨?_, fun _ x y => MonObj.mul_comp x.toMul y.toMul (t.inv ≫ f)⟩, ?_⟩
  · rw [Category.assoc, hp, ← h, Iso.inv_hom_id_assoc]
  · rintro g ⟨hg, hga⟩
    have : IsMonHom g := isMonHom_of_additive g hga
    apply (cancel_epi t.hom).mp
    rw [Iso.hom_inv_id_assoc]
    apply hu
    refine ⟨?_, fun _ x y => MonObj.mul_comp x.toMul y.toMul (t.hom ≫ g)⟩
    change (t.hom ≫ g) ≫ W.projection ≫ e.inv = V.projection
    rw [← Category.assoc (t.hom ≫ g), Category.assoc t.hom g, hg, h,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable {F : Type} [Field F] [Algebra F K] [Algebra.IsAlgebraic F K]
  {A : AbelianVariety F} {U : VectorExtension A} {V : VectorExtension B}

theorem model_universal (M : Model A.variety B.variety) (P : Model U.total V.total)
    [IsMonHom M.overIso.hom] [IsMonHom P.overIso.hom]
    (hK : V.projection.left ≫ M.proj = P.proj ≫ U.projection.left)
    (hv : V.universal) : (baseChangeExtension K U).universal :=
  universal_of_iso (V := V) (D := baseChangeExtension K U) M.overIso P.overIso
    (M.overIso_map P V.projection U.projection hK) hv

end
end Q484.Spread
