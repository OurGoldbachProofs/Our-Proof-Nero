import Mathlib

namespace Q484.Spread
open AlgebraicGeometry CategoryTheory TopologicalSpace

private theorem countable_ideals (K R : Type) [Field K] [Countable K] [CommRing R]
    (g : K →+* R) (hg : g.FiniteType) : Countable (Ideal R) := by
  classical
  let : Algebra K R := g.toAlgebra
  let : Algebra.FiniteType K R := hg
  obtain ⟨s, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (inferInstance : Algebra.FiniteType K R)
  let : Countable (MvPolynomial ↥s K) := by
    apply Function.Injective.countable (f := fun p : MvPolynomial ↥s K => AddMonoidAlgebra.coeff p)
    rintro ⟨p⟩ ⟨q⟩ h
    exact congrArg AddMonoidAlgebra.ofCoeff (show p = q from h)
  let : Countable R := hφ.countable
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  apply Function.Surjective.countable (f := fun s : Finset R => Ideal.span (s : Set R))
  intro I
  exact IsNoetherian.noetherian I

private theorem countable_affine (K : Type) [Field K] [Countable K]
    {Y : Scheme.{0}} [IsAffine Y] (f : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType f] : Countable (Closeds Y) := by
  have hf : f.appTop.hom.FiniteType :=
    HasRingHomProperty.appTop (P := @LocallyOfFiniteType) _ inferInstance
  have hK : (Scheme.ΓSpecIso (.of K)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (.of K)).inv).2
  let := countable_ideals K Γ(Y, ⊤) _ (hf.comp hK)
  let e := Y.isoSpec.inv
  apply Function.Injective.countable (f := fun C : Closeds Y =>
    PrimeSpectrum.vanishingIdeal (R := Γ(Y, ⊤)) (e ⁻¹' (C : Set Y)))
  intro C D h
  have he : e ⁻¹' (C : Set Y) = e ⁻¹' (D : Set Y) := by
    have hz := congrArg (fun I : Ideal Γ(Y, ⊤) => PrimeSpectrum.zeroLocus (I : Set Γ(Y, ⊤))) h
    dsimp only at hz
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
      PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure] at hz
    exact (C.isClosed.preimage e.continuous).closure_eq.symm.trans
      (hz.trans (D.isClosed.preimage e.continuous).closure_eq)
  apply Closeds.ext
  exact Set.preimage_injective.mpr (show Function.Surjective e from
    fun y => ⟨Y.isoSpec.hom y, by simp [e, ← Scheme.Hom.comp_apply]⟩) he

theorem countable_closed (K : Type) [Field K] [Countable K] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of K)) [IsProper f] : Countable (Closeds X) := by
  classical
  let := QuasiCompact.compactSpace_of_compactSpace f
  let 𝒰 := X.affineCover.finiteSubcover
  let : ∀ i : 𝒰.I₀, Countable (Closeds (𝒰.X i)) := by
    intro i
    have : IsAffine (𝒰.X i) := Scheme.isAffine_affineCover X (X.affineCover.idx i.1)
    exact countable_affine K (𝒰.f i ≫ f)
  apply Function.Injective.countable (f := fun C : Closeds X => fun i : 𝒰.I₀ =>
    (⟨𝒰.f i ⁻¹' (C : Set X), C.isClosed.preimage (𝒰.f i).continuous⟩ : Closeds (𝒰.X i)))
  intro C D h
  apply Closeds.ext
  ext x
  obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
  exact Set.ext_iff.mp (congrArg (fun E : Closeds (𝒰.X i) => (E : Set (𝒰.X i)))
    (congrFun h i)) y

end Q484.Spread
