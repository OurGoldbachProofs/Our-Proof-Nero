import Q484.Geometry.Lie

open CategoryTheory AlgebraicGeometry

namespace Q484.Geometry
noncomputable section
universe u

variable {K : Type u} [Field K]

/-- An essentially finite type algebra has finite-dimensional tangent space
at any rational point. A derivation is determined by the essential generators. -/
theorem derivations_finite (R : Type u) [CommRing R] [Algebra K R]
    [Module R K] [SMulCommClass K R K] [Algebra.EssFiniteType K R] :
    FiniteDimensional K (Derivation K R K) := by
  obtain ⟨s, hs⟩ := (Algebra.essFiniteType_iff K R).mp inferInstance
  let T : Derivation K R K →ₗ[K] (s → K) :=
    { toFun := fun D a => D a.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective T
  intro D E h
  have he : Set.EqOn D E (s : Set R) := fun a ha => congrFun h ⟨a, ha⟩
  apply Derivation.ext
  intro x
  obtain ⟨t, ht, hu, hxt⟩ := hs x
  have hh := Derivation.eqOn_adjoin he hxt
  rw [D.leibniz, E.leibniz, Derivation.eqOn_adjoin he ht] at hh
  have heq := add_left_cancel hh
  obtain ⟨v, rfl⟩ := hu
  simpa only [← mul_smul, Units.inv_mul, one_smul] using
    congrArg (fun z : K => (↑(v⁻¹) : R) • z) heq

private theorem base_stalk_finite (x : PrimeSpectrum K) :
    ((Scheme.ΓSpecIso (.of K)).inv ≫
      (Spec (.of K)).presheaf.germ ⊤ x trivial).hom.EssFiniteType := by
  have hx : x = IsLocalRing.closedPoint K := Subsingleton.elim _ _
  subst x
  rw [← ΓSpecIso_hom_stalkClosedPointIso_inv, Iso.inv_hom_id_assoc]
  exact (RingHom.FiniteType.of_surjective _
    (stalkClosedPointIso (.of K)).symm.commRingCatIsoToRingEquiv.surjective).essFiniteType

variable (A : Over (Spec (.of K))) (e : fieldSource K ⟶ A)
attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm

theorem lieSpace_finite [LocallyOfFiniteType A.hom] :
    FiniteDimensional K (lieSpace A e) := by
  let x := pointSupport A e
  have hc : (Lie.constants A e).EssFiniteType := by
    unfold Lie.constants
    have h : A.hom.appTop ≫ A.left.presheaf.germ ⊤ (pointSupport A e) trivial =
        (Spec (.of K)).presheaf.germ ⊤ (A.hom x) trivial ≫ A.hom.stalkMap x :=
      (A.hom.germ_stalkMap ⊤ x trivial).symm
    rw [h, ← Category.assoc]
    exact (base_stalk_finite (K := K) (A.hom x)).comp
      (LocallyOfFiniteType.stalkMap A.hom x)
  let : Algebra.EssFiniteType K (Lie.localRing A e) := hc
  exact derivations_finite (K := K) (Lie.localRing A e)

end
end Q484.Geometry

