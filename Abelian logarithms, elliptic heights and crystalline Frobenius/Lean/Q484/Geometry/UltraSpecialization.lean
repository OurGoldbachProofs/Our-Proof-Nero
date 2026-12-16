import Q484.Geometry.SectionExtension

open CategoryTheory AlgebraicGeometry

namespace Q484.Geometry

universe u

/-- The global pullback to an affine test scheme computes every field
specialization. This extends the calculation in sectionValue_fieldSpecMap. -/
theorem sectionValue_comp_spec_map {X : Scheme.{u}} {R M : Type u}
    [CommRing R] [Field M] (φ : R →+* M) (y : Spec (.of R) ⟶ X)
    (U : X.Opens) (s : Γ(X, U)) (ht : ⊤ ≤ y ⁻¹ᵁ U)
    (h : (Spec.map (CommRingCat.ofHom φ) ≫ y) (⊥ : PrimeSpectrum M) ∈ U) :
    sectionValue U s (Spec.map (CommRingCat.ofHom φ) ≫ y) h =
      φ ((Scheme.ΓSpecIso (.of R)).hom (y.appLE U ⊤ ht s)) := by
  let f := Spec.map (CommRingCat.ofHom φ)
  have he := Scheme.Hom.appLE_comp_appLE f y U ⊤ ⊤ ht le_rfl
  have happ : f.appLE ⊤ ⊤ le_rfl = f.appTop :=
    Scheme.Hom.appLE_eq_app f (U := ⊤)
  rw [happ] at he
  have hv := congrArg (fun g : Γ(X, U) ⟶ Γ(Spec (.of M), ⊤) =>
    (Scheme.ΓSpecIso (.of M)).hom (g s)) he.symm
  exact hv.trans (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ)) (y.appLE U ⊤ ht s))

/-- A section defined at the special point takes an integral value at
the generic point, reducing to its given value at the special point. -/
theorem sectionValue_specialization {X : Scheme.{u}} {L M : Type u} [Field L] [Field M]
    (R : ValuationSubring L) (res : R →+* M) (hsurj : Function.Surjective res)
    (y : Spec (.of R) ⟶ X) (U : X.Opens)
    (h : (Spec.map (CommRingCat.ofHom res) ≫ y) (⊥ : PrimeSpectrum M) ∈ U)
    (s : Γ(X, U)) :
    ∃ a : R, sectionValue U s (Spec.map (CommRingCat.ofHom res) ≫ y) h = res a ∧
      ∃ hg, sectionValue U s (Spec.map (CommRingCat.ofHom R.subtype) ≫ y) hg = (a : L) := by
  have : IsLocalHom res := IsLocalHom.of_surjective res hsurj
  have hc : IsLocalRing.closedPoint R ∈ y ⁻¹ᵁ U := by
    have he : PrimeSpectrum.comap res (⊥ : PrimeSpectrum M) = IsLocalRing.closedPoint R := by
      rw [Subsingleton.elim (⊥ : PrimeSpectrum M) (IsLocalRing.closedPoint M)]
      exact IsLocalRing.comap_closedPoint res
    exact he ▸ (show PrimeSpectrum.comap res (⊥ : PrimeSpectrum M) ∈ y ⁻¹ᵁ U from h)
  have ht : ⊤ ≤ y ⁻¹ᵁ U :=
    ((IsLocalRing.closedPoint_mem_iff (R := R) (y ⁻¹ᵁ U)).mp hc).ge
  have hg : (Spec.map (CommRingCat.ofHom R.subtype) ≫ y) (⊥ : PrimeSpectrum L) ∈ U :=
    ht (show PrimeSpectrum.comap R.subtype (⊥ : PrimeSpectrum L) ∈
      (⊤ : (Spec (.of R)).Opens) from trivial)
  exact ⟨_, sectionValue_comp_spec_map res y U s ht h, hg,
    sectionValue_comp_spec_map R.subtype y U s ht hg⟩

end Q484.Geometry
