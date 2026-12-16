import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Spread
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
universe u

variable {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c) {ρ : Type*} [Finite ρ]

include hc in
theorem descendTopSections [∀ i, IsAffine (D.obj i)] (s : ρ → Γ(c.pt, ⊤)) :
    ∃ (i : I) (t : ρ → Γ(D.obj i, ⊤)), ∀ a, (c.π.app i).appTop (t a) = s a := by
  classical
  let _ := Fintype.ofFinite ρ
  choose j t ht using fun a => exists_appTop_π_eq_of_isAffine_of_isLimit D c hc (s a)
  obtain ⟨i, hi⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image j)
  let f (a : ρ) : i ⟶ j a := (hi (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)).some
  refine ⟨i, fun a => (D.map (f a)).appTop (t a), fun a => ?_⟩
  change (c.π.app i ≫ D.map (f a)).appTop (t a) = _
  rw [c.w]
  exact ht a

include hc in
theorem descendSections [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
    (x : c.pt) (U : c.pt.Opens) (hx : x ∈ U) (s : ρ → Γ(c.pt, U)) :
    ∃ (i : I) (V : (D.obj i).Opens), IsAffineOpen V ∧ c.π.app i x ∈ V ∧
      ∃ (h : c.π.app i ⁻¹ᵁ V ≤ U) (t : ρ → Γ(D.obj i, V)),
        ∀ a, (c.π.app i).app V (t a) = c.pt.presheaf.map (homOfLE h).op (s a) := by
  obtain ⟨_, ⟨i, W, hW, rfl⟩, hxW, hWU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_preimage_isAffineOpen D c hc) hx
  have (j : Over i) : IsAffine ((opensDiagram D i W).obj j) := hW.preimage (D.map _)
  let P := c.π.app i ⁻¹ᵁ W
  let r (a : ρ) : Γ(c.pt, P) := c.pt.presheaf.map (homOfLE hWU).op (s a)
  obtain ⟨j, t, ht⟩ := descendTopSections _ _ (isLimitOpensCone D c hc i W)
    (fun a => P.topIso.inv (r a))
  let V := D.map j.hom ⁻¹ᵁ W
  have hv : c.π.app j.left ⁻¹ᵁ V = P := by
    unfold V P
    rw [← Scheme.Hom.comp_preimage, c.w]
  refine ⟨j.left, V, hW.preimage _, show x ∈ c.π.app j.left ⁻¹ᵁ V from hv.symm ▸ hxW,
    hv.le.trans hWU, fun a => V.topIso.hom (t a), fun a => ?_⟩
  have he := ht a
  change ((c.π.app j.left).resLE V P hv.ge).app ⊤ (t a) = P.topIso.inv (r a) at he
  rw [Scheme.Hom.resLE_app_top, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply] at he
  have eq := (ConcreteCategory.bijective_of_isIso P.topIso.inv).injective he
  have hh := congrArg (fun z => c.pt.presheaf.map (homOfLE hv.le).op z) eq
  change ((c.π.app j.left).appLE V P hv.ge ≫ c.pt.presheaf.map (homOfLE hv.le).op)
    (V.topIso.hom (t a)) = (c.pt.presheaf.map (homOfLE hWU).op ≫
    c.pt.presheaf.map (homOfLE hv.le).op) (s a) at hh
  erw [Scheme.Hom.appLE_map, Scheme.Hom.appLE_eq_app, ← Functor.map_comp] at hh
  exact hh

end Q484.Spread
