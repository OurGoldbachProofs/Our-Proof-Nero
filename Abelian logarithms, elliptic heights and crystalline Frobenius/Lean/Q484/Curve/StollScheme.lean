import Q484.Curve.QuotientEvaluation
import Q484.Rank.ClosedSubgroup
import Q484.Geometry.ClosedPoint

namespace Q484.Curve
open Q484.Geometry Q484.Rank CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski
noncomputable section
private theorem stoll_section_eq {K : Type} [Field K] {X : Scheme}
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


variable {K : Type} [Field K] (X : Over (Spec (.of K)))

theorem stoll_support_injective : Function.Injective (pointSupport X) := by
  intro x y h
  apply Over.OverMorphism.ext
  exact stoll_section_eq X.hom x.left y.left (Over.w x) (Over.w y) h

variable [IsAlgClosed K]

set_option backward.isDefEq.respectTransparency false in
theorem stoll_support_range [LocallyOfFiniteType X.hom] [IsSeparated X.hom] :
    Set.range (pointSupport X) = closedPoints X.left := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    have : IsClosedImmersion (x.left ≫ X.hom) := by
      rw [Over.w]
      change IsClosedImmersion (𝟙 (Spec (.of K)))
      infer_instance
    have : IsClosedImmersion x.left := IsClosedImmersion.of_comp x.left X.hom
    have he : Set.range x.left = {pointSupport X x} := by
      ext y
      constructor
      · rintro ⟨t,rfl⟩
        have ht : t = (⊥ : PrimeSpectrum K) := Subsingleton.elim (α := PrimeSpectrum K) _ _
        rw [ht]
        exact Set.mem_singleton _
      · rintro (rfl : y = pointSupport X x)
        exact ⟨(⊥ : PrimeSpectrum K),rfl⟩
    change IsClosed {pointSupport X x}
    rw [← he]
    exact (Scheme.Hom.isClosedEmbedding x.left).isClosed_range
  · exact exists_point_of_closed X z

variable (A Y : AbelianVariety K)

def stollCurvePoints (f : X ⟶ A.variety) (x : fieldSource K ⟶ X) : A.points :=
  Additive.ofMul (x ≫ f)

theorem stoll_scheme_maps (f : X ⟶ A.variety) (q : A.variety ⟶ Y.variety)
    [IsMonHom q] [LocallyOfFiniteType q.left] [Surjective q.left] :
    Continuous (stollCurvePoints X A f) ∧ Continuous (mapPoints A Y q) ∧
    Function.Surjective (mapPoints A Y q) ∧
    ∀ z : Y.points, Continuous (fun y : Y.points => y - z) := by
  refine ⟨pointZariski_continuous X A.variety f, pointZariski_continuous A.variety Y.variety q,
    quotient_points_surjective A Y q, ?_⟩
  intro z
  simpa only [sub_eq_add_neg, add_comm] using pointTranslation_continuous Y.variety (-z)

theorem stoll_scheme_generate (f : X ⟶ A.variety)
    (gen : ∀ (Z : Over (Spec (.of K))) [GrpObj Z] [IsCommMonObj Z]
      (i : Z ⟶ A.variety) [IsMonHom i] [IsClosedImmersion i.left],
      (∀ x y, ∃ z : fieldSource K ⟶ Z, z ≫ i =
        (stollCurvePoints X A f x - stollCurvePoints X A f y).toMul) → Surjective i.left) :
    ∀ H : AddSubgroup A.points, IsClosed (H : Set A.points) →
      (∀ x y, stollCurvePoints X A f x - stollCurvePoints X A f y ∈ H) → H = ⊤ := by
  intro H hc h
  obtain ⟨Z,g,c,i,hi,hcl,_,_,hr⟩ := closed_subgroup A H hc
  have hs := gen Z i (fun x y => (hr _).mp (h x y))
  apply top_unique
  intro x _
  obtain ⟨u,hu⟩ := lift_geometric_point i.left x.toMul.left
  have hw : u ≫ Z.hom = 𝟙 _ := by
    rw [← Over.w i, ← Category.assoc, hu]
    exact Over.w x.toMul
  exact (hr x).mpr ⟨Over.homMk u hw, Over.OverMorphism.ext hu⟩

end
end Q484.Curve
