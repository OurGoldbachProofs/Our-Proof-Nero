import Mathlib
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Spread
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
universe u
variable {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c) {ρ : Type*} [Finite ρ]
    [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] [∀ i, QuasiSeparatedSpace (D.obj i)]

include hc in
theorem descendTopQC [∀ i, CompactSpace (D.obj i)] (s : ρ → Γ(c.pt, ⊤)) :
    ∃ (i : I) (t : ρ → Γ(D.obj i, ⊤)), ∀ a, (c.π.app i).appTop (t a) = s a := by
  classical
  let _ := Fintype.ofFinite ρ
  choose j t ht using fun a => exists_appTop_π_eq_of_isLimit D c hc (s a)
  obtain ⟨i, hi⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image j)
  let f (a : ρ) : i ⟶ j a := (hi (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)).some
  refine ⟨i, fun a => (D.map (f a)).appTop (t a), fun a => ?_⟩
  change (c.π.app i ≫ D.map (f a)).appTop (t a) = _
  rw [c.w]
  exact (ht a).symm

include hc in
theorem descendExact (U : c.pt.Opens) (hU : IsCompact (X := c.pt) U) (s : ρ → Γ(c.pt, U)) :
    ∃ (i : I) (V : (D.obj i).Opens) (h : c.π.app i ⁻¹ᵁ V = U)
      (t : ρ → Γ(D.obj i, V)), ∀ a, (c.π.app i).appLE V U h.ge (t a) = s a := by
  obtain ⟨i, W, hW, rfl⟩ := exists_preimage_eq D c hc U hU
  have (j : Over i) : CompactSpace ((opensDiagram D i W).obj j) :=
    isCompact_iff_compactSpace.mp (QuasiCompact.isCompact_preimage _ W.2 hW)
  have (j : Over i) : QuasiSeparatedSpace ((opensDiagram D i W).obj j) :=
    (isQuasiSeparated_iff_quasiSeparatedSpace _ (D.map _ ⁻¹ᵁ _).2).mp (.of_quasiSeparatedSpace _)
  let P := c.π.app i ⁻¹ᵁ W
  obtain ⟨j, t, ht⟩ := descendTopQC _ _ (isLimitOpensCone D c hc i W)
    (fun a => P.topIso.inv (s a))
  let V := D.map j.hom ⁻¹ᵁ W
  have hv : c.π.app j.left ⁻¹ᵁ V = P := by
    unfold V P
    rw [← Scheme.Hom.comp_preimage, c.w]
  refine ⟨j.left, V, hv, fun a => V.topIso.hom (t a), fun a => ?_⟩
  have he := ht a
  change ((c.π.app j.left).resLE V P hv.ge).app ⊤ (t a) = P.topIso.inv (s a) at he
  rw [Scheme.Hom.resLE_app_top, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply] at he
  exact (ConcreteCategory.bijective_of_isIso P.topIso.inv).injective he

end Q484.Spread
