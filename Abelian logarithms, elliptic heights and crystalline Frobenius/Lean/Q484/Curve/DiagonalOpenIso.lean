import Q484.Curve.DiagonalOpenProjection
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
variable {X Y Z : Scheme.{0}}

private theorem diagonal_app_comp (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z)
    (h : f ≫ g = k) (U : X.Opens) (V : Y.Opens) (W : Z.Opens)
    (hf : U ≤ f ⁻¹ᵁ V) (hg : V ≤ g ⁻¹ᵁ W) (hk : U ≤ k ⁻¹ᵁ W) (a : Γ(Z,W)) :
    f.appLE V U hf (g.appLE W V hg a) = k.appLE W U hk a := by
  subst k
  exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE f g W V U hg hf) a

theorem diagonal_kernel_iso (e : Y ≅ Z) (p q : Y ⟶ X) (d : X ⟶ Y)
    (p' q' : Z ⟶ X) (d' : X ⟶ Z)
    (ep : e.inv ≫ p = p') (eq : e.inv ≫ q = q') (ed : d ≫ e.hom = d')
    (U : X.Opens) (W : Y.Opens) (t : Γ(X,U))
    (hp : W ≤ p ⁻¹ᵁ U) (hq : W ≤ q ⁻¹ᵁ U) (hd : U ≤ d ⁻¹ᵁ W)
    (hker : RingHom.ker (d.appLE W U hd).hom ≤
      Ideal.span {p.appLE U W hp t - q.appLE U W hq t})
    (hp' : e.inv ⁻¹ᵁ W ≤ p' ⁻¹ᵁ U) (hq' : e.inv ⁻¹ᵁ W ≤ q' ⁻¹ᵁ U)
    (hd' : U ≤ d' ⁻¹ᵁ (e.inv ⁻¹ᵁ W)) :
    RingHom.ker (d'.appLE (e.inv ⁻¹ᵁ W) U hd').hom ≤ Ideal.span {
      p'.appLE U (e.inv ⁻¹ᵁ W) hp' t - q'.appLE U (e.inv ⁻¹ᵁ W) hq' t} := by
  let V := e.inv ⁻¹ᵁ W
  have he : W ≤ e.hom ⁻¹ᵁ V := by
    unfold V
    rw [← Scheme.Hom.comp_preimage, Iso.hom_inv_id]
    exact le_rfl
  intro a ha
  have hb : e.hom.appLE V W he a ∈ RingHom.ker (d.appLE W U hd).hom :=
    (diagonal_app_comp d e.hom d' ed U W V hd he hd' a).trans ha
  obtain ⟨b,hb'⟩ := Ideal.mem_span_singleton.mp (hker hb)
  refine Ideal.mem_span_singleton.mpr ⟨e.inv.appLE W V le_rfl b,?_⟩
  have hid : (𝟙 Z : Z ⟶ Z).appLE V V (by simp) a = a := by
    exact (ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app (𝟙 Z) (U := V)) a).trans
      (by simp <;> rfl)
  calc
    a = e.inv.appLE W V le_rfl (e.hom.appLE V W he a) :=
      hid.symm.trans (diagonal_app_comp e.inv e.hom (𝟙 _) e.inv_hom_id V W V
        le_rfl he (by simp) a).symm
    _ = _ := by
      rw [hb', map_mul, map_sub, diagonal_app_comp e.inv p p' ep V W U le_rfl hp hp',
        diagonal_app_comp e.inv q q' eq V W U le_rfl hq hq']

end Q484.Curve
