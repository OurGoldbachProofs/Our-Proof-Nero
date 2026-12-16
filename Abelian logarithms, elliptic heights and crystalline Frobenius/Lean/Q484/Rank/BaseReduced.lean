import Q484.Rank.BaseAction

namespace Q484.Rank

open scoped TensorProduct

theorem reduced_etale_domain (R S : Type) [CommRing R] [IsDomain R] [CommRing S]
    [Algebra R S] [Algebra.Etale R S] : IsReduced S := by
  have := Algebra.FormallyUnramified.isReduced_of_field (FractionRing R)
    (FractionRing R ⊗[R] S)
  exact isReduced_of_injective
    (Algebra.TensorProduct.includeRight : S →ₐ[R] FractionRing R ⊗[R] S)
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R (FractionRing R)))

theorem reduced_smooth_field (K S : Type) [Field K] [CommRing S]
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

theorem reduced_smooth_spec {K : Type} [Field K] {R : CommRingCat.{0}}
    (g : Spec R ⟶ Spec (.of K)) [hg : Smooth g] : AlgebraicGeometry.IsReduced (Spec R) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)] at hg
  letI : Algebra K R := φ.hom.toAlgebra
  have : Algebra.Smooth K R := hg
  have := reduced_smooth_field K R
  infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem reduced_smooth_scheme {K : Type} [Field K] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of K)) [Smooth f] : AlgebraicGeometry.IsReduced X := by
  rw [AlgebraicGeometry.IsReduced.iff_of_openCover X X.affineCover]
  intro i
  exact reduced_smooth_spec (X.affineCover.f i ≫ f)

theorem baseOver_reduced (A : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K] :
    AlgebraicGeometry.IsReduced (baseOver A K).left :=
  reduced_smooth_scheme (pullback.snd A.variety.hom (fieldSpecMap ℚ K))

end Q484.Rank
