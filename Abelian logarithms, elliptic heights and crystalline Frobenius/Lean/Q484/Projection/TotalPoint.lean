import Q484.Projection.TotalTransfer
import Q484.Geometry.Chart

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
namespace Q484.Projection
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
universe u
variable {X Y : Scheme.{u}} {L : Type u} [Field L] (f : X ⟶ Y) (U : Y.Opens)
    (y : Spec (.of L) ⟶ X) (h : y (⊥ : PrimeSpectrum L) ∈ f ⁻¹ᵁ U)

include h in
private theorem totalPoint_range : Set.range y ⊆ Set.range (f ⁻¹ᵁ U).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x,rfl⟩
  rw [show x = (⊥ : PrimeSpectrum L) from Subsingleton.elim _ _]
  exact h

def totalPoint : Spec (.of L) ⟶ pullback U.ι f :=
  IsOpenImmersion.lift (f ⁻¹ᵁ U).ι y (totalPoint_range f U y h) ≫ (preimageIso f U).hom

@[reassoc] theorem totalPoint_snd :
    totalPoint f U y h ≫ pullback.snd U.ι f = y := by
  rw [totalPoint, Category.assoc, preimageIso_snd, IsOpenImmersion.lift_fac]

@[reassoc] theorem totalPoint_fst :
    totalPoint f U y h ≫ pullback.fst U.ι f ≫ U.ι = y ≫ f := by
  rw [pullback.condition, totalPoint_snd_assoc]

private theorem sectionValue_inclusion (V : X.Opens) (r : Γ(X,V))
    (t : Spec (.of L) ⟶ V.toScheme) (x : Spec (.of L) ⟶ X)
    (hx : t ≫ V.ι = x) (ht : x (⊥ : PrimeSpectrum L) ∈ V) :
    sectionValue V r x ht =
      (Scheme.ΓSpecIso (.of L)).hom (t.appTop (V.topIso.inv r)) := by
  subst x
  have hv : V.topIso.inv = V.ι.appLE V ⊤ V.ι_preimage_self.ge := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    rfl
  have he := Scheme.Hom.appLE_comp_appLE t V.ι V ⊤ ⊤ V.ι_preimage_self.ge
    (by rw [Scheme.Hom.preimage_top])
  have ht' : t.appLE ⊤ ⊤ (by rw [Scheme.Hom.preimage_top]) = t.appTop :=
    Scheme.Hom.appLE_eq_app t (U := ⊤)
  rw [← hv, ht'] at he
  exact congrArg (fun a : Γ(X, V) ⟶ Γ(Spec (.of L), ⊤) =>
    (Scheme.ΓSpecIso (.of L)).hom (a r)) he.symm

theorem sectionValue_totalPoint (r : Γ(X, f ⁻¹ᵁ U)) (y : Spec (.of L) ⟶ X)
    (h : y (⊥ : PrimeSpectrum L) ∈ f ⁻¹ᵁ U) :
    sectionValue (f ⁻¹ᵁ U) r y h =
      (Scheme.ΓSpecIso (.of L)).hom ((totalPoint f U y h).appTop (preimageRing f U r)) := by
  let t := IsOpenImmersion.lift (f ⁻¹ᵁ U).ι y (totalPoint_range f U y h)
  have ht : t ≫ (f ⁻¹ᵁ U).ι = y := IsOpenImmersion.lift_fac _ _ _
  have he : totalPoint f U y h ≫ (preimageIso f U).inv = t := by
    simp only [totalPoint, Category.assoc, Iso.hom_inv_id, Category.comp_id, t]
  have ha : (preimageIso f U).inv.appTop ≫ (totalPoint f U y h).appTop = t.appTop := by
    rw [← Scheme.Hom.comp_appTop, he]
  rw [preimageRing_apply]
  refine (sectionValue_inclusion (f ⁻¹ᵁ U) r t y ht h).trans ?_
  exact congrArg (Scheme.ΓSpecIso (.of L)).hom
    (ConcreteCategory.congr_hom ha.symm ((f ⁻¹ᵁ U).topIso.inv r))

end
end Q484.Projection


