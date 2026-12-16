import Q484.Spread.GroupExtension
import Q484.Spread.LawModel
import Q484.Geometry.MonHom

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Spread
open Q484.Geometry
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {F : Type} [Field F] (K : Type) [Field K] [Algebra F K]
  {A : AbelianVariety F} (U W : VectorExtension A)

def extensionArrow (g : U.total ⟶ W.total) : Prop :=
  g ≫ W.projection = U.projection ∧
    ∀ T (x y : schemePoints U.total T),
      (x + y).toMul ≫ g =
        (Additive.ofMul (x.toMul ≫ g) + Additive.ofMul (y.toMul ≫ g)).toMul

theorem universal_iff_extensionArrow :
    U.universal ↔ ∀ V : VectorExtension A, ∃! g, extensionArrow U V g := Iff.rfl

theorem extensionArrow_injective :
    Function.Injective ((Over.pullback (fieldSpecMap F K)).map :
      (U.total ⟶ W.total) → (baseChange K U.total ⟶ baseChange K W.total)) :=
  Model.field_pullback_injective (K := K) U.total

theorem extensionArrow_iff_monHom (g : U.total ⟶ W.total) :
    extensionArrow U W g ↔ g ≫ W.projection = U.projection ∧ IsMonHom g :=
  ⟨fun h => ⟨h.1, isMonHom_of_additive g h.2⟩, fun ⟨h, hm⟩ =>
    ⟨h, fun _ x y => MonObj.mul_comp x.toMul y.toMul g⟩⟩

theorem baseChange_monHom_iff {X Y : Over (Spec (.of F))} [GrpObj X] [GrpObj Y]
    (g : X ⟶ Y) :
    IsMonHom ((Over.pullback (fieldSpecMap F K)).map g) ↔ IsMonHom g := by
  constructor
  · intro h
    apply isMonHom_of_additive
    intro T x y
    change (x.toMul * y.toMul) ≫ g = (x.toMul ≫ g) * (y.toMul ≫ g)
    apply Model.field_pullback_injective (K := K) T
    rw [Functor.map_comp, Functor.map_mul, Functor.map_mul, Functor.map_comp,
      Functor.map_comp, MonObj.mul_comp]
  · intro h
    infer_instance

/-- Projection compatibility and additivity can be checked after any field extension. -/
theorem extensionArrow_map_iff (g : U.total ⟶ W.total) :
    (((Over.pullback (fieldSpecMap F K)).map g) ≫
      (Over.pullback (fieldSpecMap F K)).map W.projection =
      (Over.pullback (fieldSpecMap F K)).map U.projection ∧
      ∀ T (x y : schemePoints (baseChange K U.total) T),
        (x + y).toMul ≫ (Over.pullback (fieldSpecMap F K)).map g =
          (Additive.ofMul (x.toMul ≫ (Over.pullback (fieldSpecMap F K)).map g) +
            Additive.ofMul (y.toMul ≫ (Over.pullback (fieldSpecMap F K)).map g)).toMul) ↔
      extensionArrow U W g := by
  rw [extensionArrow_iff_monHom, ← Functor.map_comp,
    (Model.field_pullback_injective (K := K) U.total).eq_iff, ← baseChange_monHom_iff K g]
  exact and_congr_right fun _ =>
    ⟨isMonHom_of_additive _, fun _ _ x y => MonObj.mul_comp x.toMul y.toMul _⟩

variable [Algebra.IsAlgebraic F K]

theorem extensionArrow_baseChange_iff (g : U.total ⟶ W.total) :
    extensionArrow (baseChangeExtension K U) (baseChangeExtension K W)
      ((Over.pullback (fieldSpecMap F K)).map g) ↔ extensionArrow U W g :=
  extensionArrow_map_iff K U W g

theorem extensionArrow_unique_of_baseChange
    (h : (baseChangeExtension K U).universal)
    {g g' : U.total ⟶ W.total} (hg : extensionArrow U W g) (hg' : extensionArrow U W g') :
    g = g' := by
  apply extensionArrow_injective K U W
  exact (h (baseChangeExtension K W)).unique
    ((extensionArrow_baseChange_iff K U W g).mpr hg)
    ((extensionArrow_baseChange_iff K U W g').mpr hg')

theorem universal_of_arrows_descend (h : (baseChangeExtension K U).universal)
    (down : ∀ V : VectorExtension A,
      ∀ a : (baseChangeExtension K U).total ⟶ (baseChangeExtension K V).total,
        extensionArrow (baseChangeExtension K U) (baseChangeExtension K V) a →
          ∃ b : U.total ⟶ V.total, (Over.pullback (fieldSpecMap F K)).map b = a) :
    U.universal := by
  intro V
  obtain ⟨a, ha, _⟩ := h (baseChangeExtension K V)
  obtain ⟨b, hb⟩ := down V a ha
  have hg := (extensionArrow_baseChange_iff K U V b).mp (hb.symm ▸ ha)
  exact ⟨b, hg, fun _ hc => extensionArrow_unique_of_baseChange K U V h hc hg⟩

end
end Q484.Spread
