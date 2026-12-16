import Q484.Curve.MixedModel

namespace Q484.Curve
open Q484.Geometry Filter Topology CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
variable {k : Type} [Field k] (K : Type) [Field K] [Algebra k K] [Algebra.IsIntegral k K]

theorem model_affine_fixed_eventually {R : CommRingCat.{0}} (a : CommRingCat.of k ⟶ R)
    (ha : a.hom.FiniteType) (b : R ⟶ CommRingCat.of K) (hab : a ≫ b = CommRingCat.ofHom (algebraMap k K)) :
    ∀ᶠ σ : K ≃ₐ[k] K in 𝓝 1,
      b ≫ CommRingCat.ofHom σ.toRingEquiv.toRingHom = b := by
  letI := a.hom.toAlgebra
  let φ : R →ₐ[k] K :=
    { b.hom with
      commutes' := fun q => DFunLike.congr_fun
        (congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of K => f.hom) hab) q }
  have hft : Algebra.FiniteType k R := ha
  obtain ⟨s, hs⟩ := hft.out
  have he : ∀ᶠ σ : K ≃ₐ[k] K in 𝓝 1, ∀ z ∈ s, σ (φ z) = φ z := by
    rw [Filter.eventually_all_finset]
    intro z _
    exact (stabilizer_isOpen_of_isIntegral (K := k) (φ z)).mem_nhds
      (show (1 : K ≃ₐ[k] K) • φ z = φ z from one_smul _ _)
  filter_upwards [he] with σ hσ
  have hh : σ.toAlgHom.comp φ = φ := AlgHom.ext_of_adjoin_eq_top hs hσ
  ext z
  exact DFunLike.congr_fun hh z

theorem model_point_fixed_eventually (A : AbelianVariety k) (x : A.pointsOver K) :
    ∀ᶠ σ : K ≃ₐ[k] K in 𝓝 1, σ • x = x := by
  let X := A.variety.left
  let p : X := x.toMul.left (⊥ : PrimeSpectrum K)
  let U := (X.affineCover.f (X.affineCover.idx p)).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange _
  have hr : Set.range x.toMul.left ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨z, rfl⟩
    have hz : z = (⊥ : PrimeSpectrum K) := Subsingleton.elim (α := PrimeSpectrum K) _ _
    rw [hz]
    exact X.affineCover.covers p
  let y := IsOpenImmersion.lift hU.fromSpec x.toMul.left hr
  have hy : y ≫ hU.fromSpec = x.toMul.left := IsOpenImmersion.lift_fac _ _ _
  let a := Spec.preimage (hU.fromSpec ≫ A.variety.hom)
  have ha : LocallyOfFiniteType (Spec.map a) := by
    unfold a
    rw [Spec.map_preimage]
    infer_instance
  have hft : a.hom.FiniteType := HasRingHomProperty.Spec_iff.mp ha
  have hab : a ≫ Spec.preimage y = CommRingCat.ofHom (algebraMap k K) := by
    apply Spec.map_injective
    unfold a
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, ← Category.assoc, hy]
    exact Over.w x.toMul
  filter_upwards [model_affine_fixed_eventually K a hft (Spec.preimage y) hab] with σ hσ
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫ x.toMul.left = x.toMul.left
  have he := congrArg Spec.map hσ
  rw [Spec.map_comp, Spec.map_preimage] at he
  rw [← hy, ← Category.assoc, he]

theorem model_field_stabilizer (A : AbelianVariety k) (x : A.pointsOver K) :
    IsOpen {σ : K ≃ₐ[k] K | σ • x = x} := by
  rw [isOpen_iff_mem_nhds]
  intro σ hσ
  change σ • x = x at hσ
  have h : Continuous (fun τ : K ≃ₐ[k] K => σ⁻¹ * τ) := continuous_const.mul continuous_id
  have ht : Tendsto (fun τ : K ≃ₐ[k] K => σ⁻¹ * τ) (𝓝 σ) (𝓝 1) := by
    simpa only [ContinuousAt, inv_mul_cancel] using (h.continuousAt (x := σ))
  filter_upwards [ht.eventually (model_point_fixed_eventually K A x)] with τ hτ
  change (σ⁻¹ * τ) • x = x at hτ
  rw [mul_smul] at hτ
  exact (inv_smul_eq_iff.mp hτ).trans hσ

theorem modelAction_stabilizer {K : Type} [Field K] [Algebra k K] [Algebra.IsIntegral k K]
    (A : AbelianVariety K) (B : AbelianVariety k)
    (e : A.variety ≅ ambientBase B.variety K) [IsMonHom e.hom] (x : A.points) :
    letI := modelAction A B e
    IsOpen {σ : K ≃ₐ[k] K | σ • x = x} := by
  letI := modelAction A B e
  have h := model_field_stabilizer K B (modelPointEquiv A B e x)
  convert h using 1
  ext σ
  change σ • x = x ↔ σ • modelPointEquiv A B e x = modelPointEquiv A B e x
  rw [← modelPointEquiv_smul A B e σ x, (modelPointEquiv A B e).injective.eq_iff]

end Q484.Curve


