import Q484.Geometry.ConnectedField
import Q484.Geometry.Milne
import Q484.Geometry.AdaptedParameters

namespace Q484.Geometry
open scoped TensorProduct

private theorem reduced_etale_domain (R S : Type) [CommRing R] [IsDomain R] [CommRing S]
    [Algebra R S] [Algebra.Etale R S] : IsReduced S := by
  have := Algebra.FormallyUnramified.isReduced_of_field (FractionRing R)
    (FractionRing R ⊗[R] S)
  exact isReduced_of_injective
    (Algebra.TensorProduct.includeRight : S →ₐ[R] FractionRing R ⊗[R] S)
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R (FractionRing R)))

private theorem reduced_smooth_field (K S : Type) [Field K] [CommRing S]
    [Algebra K S] [Algebra.Smooth K S] : IsReduced S := by
  constructor
  intro x hx
  apply eq_zero_of_localization
  intro J hJ
  obtain ⟨f, hf, n, a, ht, he⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := K) (p := J)
  have := reduced_etale_domain (MvPolynomial (Fin n) K) (Localization.Away f)
  have hz := (hx.map (algebraMap S (Localization.Away f))).eq_zero
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f)
    (Localization.Away f) x).mp hz
  apply (IsLocalization.map_eq_zero_iff J.primeCompl (Localization.AtPrime J) x).mpr
  exact ⟨⟨m.val, Submonoid.powers_le.mpr (show f ∈ J.primeCompl from hf) m.property⟩, hm⟩

open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits

private theorem reduced_smooth_spec {K : Type} [Field K] {R : CommRingCat.{0}}
    (g : Spec R ⟶ Spec (.of K)) [hg : Smooth g] : AlgebraicGeometry.IsReduced (Spec R) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)] at hg
  letI : Algebra K R := φ.hom.toAlgebra
  have : Algebra.Smooth K R := hg
  have := reduced_smooth_field K R
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem reduced_smooth_scheme {K : Type} [Field K] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of K)) [Smooth f] : AlgebraicGeometry.IsReduced X := by
  rw [AlgebraicGeometry.IsReduced.iff_of_openCover X X.affineCover]
  intro i
  exact reduced_smooth_spec (X.affineCover.f i ≫ f)

theorem AbelianVariety.global_constant {K : Type} [Field K] (A : AbelianVariety K)
    (x : Γ(A.variety.left, ⊤)) : ∃ k : K, x = baseConstant A.variety k := by
  have := A.connected_base
  have := reduced_smooth_scheme A.variety.hom
  let f := A.variety.hom
  let X := A.variety.left
  have : UniversallyClosed (X.toSpecΓ ≫ Spec.map f.appTop) := by
    rw [← Scheme.toSpecΓ_naturality]
    have : UniversallyClosed f := inferInstanceAs (UniversallyClosed A.variety.hom)
    infer_instance
  have : UniversallyClosed X.toSpecΓ := .of_comp_of_isSeparated _ (Spec.map f.appTop)
  have : CompactSpace X := (quasiCompact_iff_compactSpace A.variety.hom).mp inferInstance
  have : ConnectedSpace (PrimeSpectrum Γ(X, ⊤)) :=
    X.toSpecΓ.surjective.connectedSpace X.toSpecΓ.continuous
  let F := (Scheme.ΓSpecIso (.of K)).inv ≫ A.variety.hom.appTop
  have hi : F.hom.IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2 (e := (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed A.variety.hom
  have : Ring.KrullDimLE 0 Γ(X, ⊤) := by
    rw [Ring.krullDimLE_zero_iff]
    intro I hI
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' F.hom hi I
      ((hI.comap F.hom).isMaximal')
  let ev := (A.origin.left.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom).hom
  have : Nontrivial Γ(X, ⊤) := ev.domain_nontrivial
  have hfield := connectedField Γ(X, ⊤)
  have hinj : Function.Injective ev := by
    letI := hfield.toField
    exact ev.injective
  refine ⟨ev x, hinj ?_⟩
  have hw : A.origin.left ≫ A.variety.hom = 𝟙 (Spec (.of K)) := Over.w A.origin
  change ev x = (Scheme.ΓSpecIso (.of K)).hom ((A.origin.left ≫ A.variety.hom).appTop
    ((Scheme.ΓSpecIso (.of K)).inv (ev x)))
  rw [hw]
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).inv_hom_id (ev x)).symm

end Q484.Geometry


