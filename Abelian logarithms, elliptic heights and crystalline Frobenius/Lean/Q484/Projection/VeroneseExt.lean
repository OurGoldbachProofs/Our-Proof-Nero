import Q484.Projection.VeroneseCoordinates

open CategoryTheory AlgebraicGeometry MvPolynomial Q484.Projection.ProjectiveChart
namespace Q484.Projection.Veronese
noncomputable section
open scoped Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {ι F : Type} [Field F] {T : Scheme.{0}}

theorem pull_factor (u : T ⟶ space ι F) (i : ι) (hi : u ⁻¹ᵁ U F i = ⊤) :
    T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (pull u i hi)) ≫
      (affine_U F i).isoSpec.inv ≫ (U F i).ι = u := by
  apply (cancel_epi (T.topIso.hom)).mp
  change (⊤ : T.Opens).ι ≫ T.toSpecΓ ≫ Spec.map (u.appLE (U F i) ⊤ (by rw [hi])) ≫
    (affine_U F i).isoSpec.inv ≫ (U F i).ι = (⊤ : T.Opens).ι ≫ u
  rw [← Category.assoc, ← Scheme.Opens.toSpecΓ_top,
    Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc, IsAffineOpen.toSpecΓ_isoSpec_inv_assoc,
    Scheme.Hom.resLE_comp_ι]

theorem pull_constant (u : T ⟶ space ι F) (i : ι) (hi : u ⁻¹ᵁ U F i = ⊤) :
    CommRingCat.ofHom ((pull u i hi).comp ((chartEquiv F i).toRingHom.comp C)) =
      (Scheme.ΓSpecIso (.of F)).inv ≫ (u ≫ projection ι F).appTop := by
  have he : T.toSpecΓ ≫ Spec.map
      (CommRingCat.ofHom ((pull u i hi).comp ((chartEquiv F i).toRingHom.comp C))) =
      u ≫ projection ι F := by
    change T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ((chartEquiv F i).toRingHom.comp C) ≫
      CommRingCat.ofHom (pull u i hi)) = _
    rw [Spec.map_comp, ← chart_projection]
    simpa only [Category.assoc] using
      congrArg (fun f => f ≫ projection ι F) (pull_factor u i hi)
  rw [← he, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
    ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

theorem coord_ext (u v : T ⟶ space ι F) (i : ι) (hi : u ⁻¹ᵁ U F i = ⊤)
    (hv : v ⁻¹ᵁ U F i = ⊤) (hbase : u ≫ projection ι F = v ≫ projection ι F)
    (h : ∀ j, coord u i hi j = coord v i hv j) : u = v := by
  have hc := pull_constant u i hi
  rw [hbase, ← pull_constant v i hv] at hc
  have hp : (pull u i hi).comp (chartEquiv F i).toRingHom =
      (pull v i hv).comp (chartEquiv F i).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hc) a
    · intro j
      change pull u i hi (chartEquiv F i (X j)) = pull v i hv (chartEquiv F i (X j))
      rw [chartEquiv_X]
      exact h j.val
  have he : pull u i hi = pull v i hv := by
    apply RingHom.ext
    intro s
    obtain ⟨p, rfl⟩ := (chartEquiv F i).surjective s
    exact DFunLike.congr_fun hp p
  exact (pull_factor u i hi).symm.trans (by rw [he, pull_factor])

end
end Q484.Projection.Veronese
