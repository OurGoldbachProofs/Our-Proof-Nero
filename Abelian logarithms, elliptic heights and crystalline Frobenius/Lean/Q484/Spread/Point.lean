import Q484.Geometry.Points

open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.Spread
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

private theorem descend_ring {R : Type u} [CommRing R] (a : K →+* R)
    (ha : a.FiniteType) (b : R →+* L) (hb : b.comp a = algebraMap K L) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧
      ∃ c : R →+* E, c.comp a = algebraMap K E ∧ (algebraMap E L).comp c = b := by
  classical
  let _ := a.toAlgebra
  let g : R →ₐ[K] L := { b with commutes' := fun r => DFunLike.congr_fun hb r }
  obtain ⟨s, hs⟩ := ha.1
  let E := IntermediateField.adjoin K (↑(s.image g) : Set L)
  have he : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin
    fun z _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) z).isIntegral
  have h : (⊤ : Subalgebra K R) ≤ E.toSubalgebra.comap g := by
    rw [← hs]
    exact Algebra.adjoin_le fun z hz => IntermediateField.subset_adjoin K _
      (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
  let c := g.codRestrict E.toSubalgebra (fun z => h (Algebra.mem_top))
  refine ⟨E, he, c.toRingHom, ?_, rfl⟩
  exact RingHom.ext fun z => c.commutes z

private theorem descend_affine {R : CommRingCat.{u}} (f : Spec R ⟶ Spec (.of K))
    [LocallyOfFiniteType f] (x : Spec (.of L) ⟶ Spec R)
    (hx : x ≫ f = fieldSpecMap K L) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧
      ∃ y : Spec (.of E) ⟶ Spec R, y ≫ f = fieldSpecMap K E ∧ fieldSpecMap E L ≫ y = x := by
  have ht : LocallyOfFiniteType (Spec.map (Spec.preimage f)) := by
    rw [Spec.map_preimage]
    infer_instance
  have ha : (Spec.preimage f).hom.FiniteType := HasRingHomProperty.Spec_iff.mp ht
  have hb : Spec.preimage f ≫ Spec.preimage x = CommRingCat.ofHom (algebraMap K L) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
    exact hx
  obtain ⟨E, he, c, hc, hd⟩ := descend_ring (Spec.preimage f).hom ha (Spec.preimage x).hom
    (congrArg CommRingCat.Hom.hom hb)
  refine ⟨E, he, Spec.map (CommRingCat.ofHom c), ?_, ?_⟩
  · conv_lhs => rhs; rw [← Spec.map_preimage f]
    rw [← Spec.map_comp]
    exact congrArg Spec.map (show Spec.preimage f ≫ CommRingCat.ofHom c =
      CommRingCat.ofHom (algebraMap K E) from CommRingCat.hom_ext hc)
  · unfold fieldSpecMap
    rw [← Spec.map_comp, ← Spec.map_preimage x]
    exact congrArg Spec.map (CommRingCat.hom_ext hd)

theorem exists_finite_point {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    [LocallyOfFiniteType f] (x : Spec (.of L) ⟶ X) (hx : x ≫ f = fieldSpecMap K L) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧
      ∃ y : Spec (.of E) ⟶ X, y ≫ f = fieldSpecMap K E ∧ fieldSpecMap E L ≫ y = x := by
  let i := X.affineCover.idx (x (⊥ : PrimeSpectrum L))
  let j := X.affineCover.f i
  have hj : IsOpenImmersion j := by
    unfold j
    infer_instance
  have h : Set.range x ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    rw [show z = (⊥ : PrimeSpectrum L) from Subsingleton.elim _ _]
    exact X.affineCover.covers _
  have ht : LocallyOfFiniteType (j ≫ f) := by infer_instance
  let w := IsOpenImmersion.lift j x h
  have hw : w ≫ j = x := IsOpenImmersion.lift_fac j x h
  have hw' : w ≫ j ≫ f = fieldSpecMap K L := by rw [← Category.assoc, hw, hx]
  obtain ⟨E, he, y, hy, hz⟩ := @descend_affine K L _ _ _ _ _ (j ≫ f) ht w hw'
  let y' : Spec (.of E) ⟶ X.affineCover.X i := y
  have hz' : fieldSpecMap E L ≫ y' = w := hz
  refine ⟨E, he, y' ≫ j, ?_, ?_⟩
  · exact (Category.assoc y' j f).trans hy
  · exact (Category.assoc (fieldSpecMap E L) y' j).symm.trans
      ((congrArg (fun t => t ≫ j) hz').trans hw)

end Q484.Spread
