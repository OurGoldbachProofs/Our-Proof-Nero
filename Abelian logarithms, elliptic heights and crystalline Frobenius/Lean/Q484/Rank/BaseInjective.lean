import Q484.Rank.BaseSupport

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj

private theorem section_eq_of_support {K : Type} [Field K] {X : Scheme}
    (π : X ⟶ Spec (.of K)) (f g : Spec (.of K) ⟶ X)
    (hf : f ≫ π = 𝟙 _) (hg : g ≫ π = 𝟙 _)
    (he : f (⊥ : PrimeSpectrum K) = g (⊥ : PrimeSpectrum K)) : f = g := by
  obtain ⟨⟨x,u⟩, rfl⟩ := (Scheme.SpecToEquivOfField K X).symm.surjective f
  obtain ⟨⟨y,v⟩, rfl⟩ := (Scheme.SpecToEquivOfField K X).symm.surjective g
  change (Spec.map u ≫ X.fromSpecResidueField x) (⊥ : PrimeSpectrum K) =
    (Spec.map v ≫ X.fromSpecResidueField y) (⊥ : PrimeSpectrum K) at he
  change X.fromSpecResidueField x (Spec.map u (⊥ : PrimeSpectrum K)) = X.fromSpecResidueField y (Spec.map v (⊥ : PrimeSpectrum K)) at he
  have hxy : x = y := (Scheme.fromSpecResidueField_apply x (Spec.map u (⊥ : PrimeSpectrum K))).symm.trans (he.trans (Scheme.fromSpecResidueField_apply y (Spec.map v (⊥ : PrimeSpectrum K))))
  subst y
  let a := Spec.preimage (X.fromSpecResidueField x ≫ π)
  have hu : a ≫ u = 𝟙 _ := by
    rw [← Spec.map_inj, Spec.map_comp, Spec.map_id]
    unfold a
    rw [Spec.map_preimage, ← Category.assoc]
    exact hf
  have hv : a ≫ v = 𝟙 _ := by
    rw [← Spec.map_inj, Spec.map_comp, Spec.map_id]
    unfold a
    rw [Spec.map_preimage, ← Category.assoc]
    exact hg
  have hua : u ≫ a = 𝟙 _ := by
    apply CommRingCat.hom_ext
    ext z
    apply u.hom.injective
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hu) (u.hom z)
  have huv : u = v := by
    calc
      u = u ≫ (a ≫ v) := by rw [hv, Category.comp_id]
      _ = v := by rw [← Category.assoc, hua, Category.id_comp]
  subst v
  rfl

theorem baseSupport_injective (A : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K] :
    Function.Injective (baseSupport A K) := by
  intro x y h
  have he := section_eq_of_support _ _ _ (baseLift_snd A K x) (baseLift_snd A K y) h
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  rw [← baseLift_fst A K x, ← baseLift_fst A K y, he]

end Q484.Rank


