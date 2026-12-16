import Q484.Rank.ClosedRealization
import Q484.Rank.BaseInjective
import Q484.Geometry.Galois
import Q484.Curve.StollGeometry

namespace Q484.Curve
open Q484.Geometry CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosure K L]

private theorem stollConjugateEmbeddings {R : Type} [Field R]
    (a : K →+* R) (u v : R →+* L)
    (hu : ∀ x, u (a x) = algebraMap K L x)
    (hv : ∀ x, v (a x) = algebraMap K L x) :
    ∃ σ : L ≃ₐ[K] L, ∀ x, σ (u x) = v x := by
  letI : Algebra K R := a.toAlgebra
  letI : Algebra R L := u.toAlgebra
  letI : IsScalarTower K R L := IsScalarTower.of_algebraMap_eq fun x => (hu x).symm
  let b : R →ₐ[K] L := { v with commutes' := hv }
  let σ := AlgEquiv.ofBijective (b.liftNormal L) (AlgHom.normal_bijective K L L _)
  exact ⟨σ,fun x => b.liftNormal_commutes L x⟩

private theorem stollConjugateMaps {X : Scheme} (π : X ⟶ Spec (.of K))
    (f g : Spec (.of L) ⟶ X) (hf : f ≫ π = fieldSpecMap K L)
    (hg : g ≫ π = fieldSpecMap K L)
    (he : f (⊥ : PrimeSpectrum L) = g (⊥ : PrimeSpectrum L)) :
    ∃ σ : L ≃ₐ[K] L, (galoisArrow σ).left ≫ f = g := by
  obtain ⟨⟨x,u⟩,rfl⟩ := (Scheme.SpecToEquivOfField L X).symm.surjective f
  obtain ⟨⟨y,v⟩,rfl⟩ := (Scheme.SpecToEquivOfField L X).symm.surjective g
  change X.fromSpecResidueField x (Spec.map u (⊥ : PrimeSpectrum L)) =
    X.fromSpecResidueField y (Spec.map v (⊥ : PrimeSpectrum L)) at he
  have hxy : x = y := (Scheme.fromSpecResidueField_apply x _).symm.trans
    (he.trans (Scheme.fromSpecResidueField_apply y _))
  subst y
  let a := Spec.preimage (X.fromSpecResidueField x ≫ π)
  have hu : a ≫ u = CommRingCat.ofHom (algebraMap K L) := by
    rw [← Spec.map_inj,Spec.map_comp]
    unfold a
    rw [Spec.map_preimage,← Category.assoc]
    exact hf
  have hv : a ≫ v = CommRingCat.ofHom (algebraMap K L) := by
    rw [← Spec.map_inj,Spec.map_comp]
    unfold a
    rw [Spec.map_preimage,← Category.assoc]
    exact hg
  obtain ⟨σ,hσ⟩ := stollConjugateEmbeddings a.hom u.hom v.hom
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hu))
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hv))
  have eq : u ≫ CommRingCat.ofHom σ.toRingEquiv.toRingHom = v := by
    apply CommRingCat.hom_ext
    exact RingHom.ext hσ
  refine ⟨σ,?_⟩
  change Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫
    Spec.map u ≫ X.fromSpecResidueField x = Spec.map v ≫ X.fromSpecResidueField x
  rw [← Category.assoc,← Spec.map_comp,eq]

private theorem stollLiftRange {S : Scheme.{0}} {X Y Z : Over S}
    (i : X ⟶ Z) [IsClosedImmersion i.left] (g : Y ⟶ Z)
    [AlgebraicGeometry.IsReduced Y.left]
    (h : Set.range g.left ⊆ Set.range i.left) :
    ∃ j : Y ⟶ X, j ≫ i = g := by
  have hk : i.left.ker ≤ g.left.ker := by
    rw [← map_bot g.left, le_map_iff_comap_le, le_bot_iff,
      ← support_eq_top_iff, support_comap, ← top_le_iff]
    intro y _
    exact i.left.range_subset_ker_support (h ⟨y, rfl⟩)
  let j := IsClosedImmersion.lift i.left g.left hk
  have hj : j ≫ i.left = g.left := IsClosedImmersion.lift_fac _ _ _
  have hw : j ≫ X.hom = Y.hom := by
    rw [← Over.w i, ← Category.assoc, hj, Over.w g]
  exact ⟨Over.homMk j hw, Over.OverMorphism.ext hj⟩

private theorem stollReduced {Z : Scheme.{0}} (W : Closeds Z) :
    AlgebraicGeometry.IsReduced (vanishingIdeal W).subscheme := by
  rw [AlgebraicGeometry.IsReduced.iff_of_openCover _
    (vanishingIdeal W).subschemeCover.openCover]
  intro U
  change Z.affineOpens at U
  change AlgebraicGeometry.IsReduced (Spec (.of (Γ(Z, U.1) ⧸ (vanishingIdeal W).ideal U)))
  apply (AlgebraicGeometry.affine_isReduced_iff _).mpr
  apply (Ideal.isRadical_iff_quotient_reduced _).mp
  rw [vanishingIdeal_ideal]
  exact PrimeSpectrum.isRadical_vanishingIdeal _


variable (A : AbelianVariety K)

private def stollSupport (x : A.pointsOver L) : A.variety.left :=
  x.toMul.left (⊥ : PrimeSpectrum L)

private theorem stollSupportClosed (x : A.pointsOver L) :
    IsClosed ({stollSupport A x} : Set A.variety.left) := by
  have : IsIntegralHom (x.toMul.left ≫ A.variety.hom) := by
    rw [Over.w]
    change IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap K L)))
    rw [IsIntegralHom.SpecMap_iff]
    exact fun z => Algebra.IsIntegral.isIntegral z
  have : IsIntegralHom x.toMul.left := IsIntegralHom.of_comp _ A.variety.hom
  have hr : Set.range x.toMul.left = {stollSupport A x} := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      have hz : z = (⊥ : PrimeSpectrum L) := Subsingleton.elim (α := PrimeSpectrum L) _ _
      rw [hz]
      rfl
    · rintro (rfl : y = stollSupport A x)
      exact ⟨(⊥ : PrimeSpectrum L),rfl⟩
  rw [← hr]
  exact x.toMul.left.isClosedMap.isClosed_range

/- §12.2, lines 4307–4310. A finite Galois-stable set of geometric points
is exactly the geometric locus of a finite reduced closed subscheme over K. -/
set_option maxHeartbeats 900000 in
theorem stoll_finite_reduced (S : Set (A.pointsOver L)) (fin : S.Finite)
    (stable : ∀ (σ : L ≃ₐ[K] L) x, x ∈ S → σ • x ∈ S) :
    ∃ (Z : Over (Spec (.of K))) (i : Z ⟶ A.variety),
      IsClosedImmersion i.left ∧ AlgebraicGeometry.IsReduced Z.left ∧
      AlgebraicGeometry.IsFinite Z.hom ∧
      ∀ x : A.pointsOver L, x ∈ S ↔
        ∃ y : Over.mk (fieldSpecMap K L) ⟶ Z, y ≫ i = x.toMul := by
  classical
  let W := stollSupport A '' S
  have hW : IsClosed W := by
    have eq : W = ⋃ x ∈ S, {stollSupport A x} := by ext; simp [W,eq_comm]
    rw [eq]
    exact fin.isClosed_biUnion (fun x _ => stollSupportClosed A x)
  let I := vanishingIdeal (X := A.variety.left) ⟨W,hW⟩
  let Z := Over.mk (I.subschemeι ≫ A.variety.hom)
  let i : Z ⟶ A.variety := Over.homMk I.subschemeι rfl
  have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have hr : Set.range i.left = W := I.range_subschemeι
  have : IsProper Z.hom := inferInstanceAs (IsProper (I.subschemeι ≫ A.variety.hom))
  have : LocallyQuasiFinite Z.hom := by
    apply LocallyQuasiFinite.of_finite_preimage_singleton
    intro z
    apply Set.Finite.of_finite_image (f := i.left) _ i.left.isClosedEmbedding.injective.injOn
    apply (fin.image (stollSupport A)).subset
    rw [show stollSupport A '' S = Set.range i.left from hr.symm]
    exact Set.image_subset_range _ _
  refine ⟨Z,i,inferInstance,stollReduced ⟨W,hW⟩,
    AlgebraicGeometry.IsFinite.of_isProper_of_locallyQuasiFinite _,?_⟩
  intro x
  constructor
  · intro hx
    have : AlgebraicGeometry.IsReduced (Over.mk (fieldSpecMap K L)).left := by
      change AlgebraicGeometry.IsReduced (Spec (.of L))
      exact (AlgebraicGeometry.affine_isReduced_iff _).mpr (inferInstanceAs (_root_.IsReduced L))
    apply stollLiftRange i x.toMul
    rw [hr]
    rintro _ ⟨z,rfl⟩
    have hz : z = (⊥ : PrimeSpectrum L) := Subsingleton.elim (α := PrimeSpectrum L) _ _
    rw [hz]
    exact ⟨x,hx,rfl⟩
  · rintro ⟨y,hy⟩
    have hz : stollSupport A x ∈ Set.range i.left := by
      unfold stollSupport
      rw [← hy]
      exact ⟨y.left (⊥ : PrimeSpectrum L),rfl⟩
    rw [hr] at hz
    obtain ⟨z,hz,he⟩ := hz
    obtain ⟨σ,hσ⟩ := stollConjugateMaps A.variety.hom z.toMul.left x.toMul.left
      (Over.w _) (Over.w _) he
    have eq : σ • z = x := Additive.toMul.injective (Over.OverMorphism.ext hσ)
    exact eq ▸ stable σ z hz




/-- Apply the geometric descent to the image of the algebraic common zeros.
The comparison of augmented ranks supplies the required Galois stability. -/
theorem stoll_image_subscheme {X V F : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V]
    (Γ : AddSubgroup (A.pointsOver L)) (f : X → A.pointsOver L)
    (log : A.pointsOver L →+ V) (fin : (commonZeros Γ f log F).Finite)
    (preserves : ∀ (σ : L ≃ₐ[K] L) x, σ • f x ∈ Set.range f)
    (aug : ∀ (σ : L ≃ₐ[K] L) a,
      Module.finrank F (Submodule.span F (insert (log a) (log '' (Γ : Set (A.pointsOver L))))) =
      Module.finrank F (Submodule.span F (insert (log (σ • a)) (log '' (Γ : Set (A.pointsOver L)))))) :
    ∃ (Z : Over (Spec (.of K))) (i : Z ⟶ A.variety),
      IsClosedImmersion i.left ∧ AlgebraicGeometry.IsReduced Z.left ∧
      AlgebraicGeometry.IsFinite Z.hom ∧
      ∀ x : A.pointsOver L, x ∈ f '' commonZeros Γ f log F ↔
        ∃ y : Over.mk (fieldSpecMap K L) ⟶ Z, y ≫ i = x.toMul := by
  apply stoll_finite_reduced A _ (fin.image f)
  intro σ x hx
  exact stoll_image_stable Γ f log (restrictPoints A.variety (galoisArrow σ))
    (preserves σ) (aug σ) ⟨x,hx,rfl⟩

end
end Q484.Curve
