import Q484.Curve.ModelHomDescent
import Q484.Curve.EndTorsionFree
import Q484.Rank.EndTensor
import Q484.Rank.RationalAction

open CategoryTheory Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Curve
open Q484.Rank AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct
variable {k : Type} [Field k]

/-- Image of rational group scheme endomorphisms acting on K-points. -/
noncomputable def fieldEndRing (A : AbelianVariety k) (K : Type) [Field K] [Algebra k K] :
    Subring (AddMonoid.End (A.pointsOver K)) where
  carrier := {u | ∃ f : A.variety ⟶ A.variety, IsMonHom f ∧
    ∀ x : A.pointsOver K, u x = Additive.ofMul (x.toMul ≫ f)}
  zero_mem' := by
    refine ⟨1, ?_, fun x => ?_⟩
    · rw [CategoryTheory.Hom.one_def]
      infer_instance
    · exact congrArg Additive.ofMul (MonObj.comp_one (M := A.variety) x.toMul).symm
  one_mem' := by
    exact ⟨𝟙 _, inferInstance, fun x => congrArg Additive.ofMul (Category.comp_id x.toMul).symm⟩
  add_mem' := by
    rintro u v ⟨f, hf, hu⟩ ⟨g, hg, hv⟩
    refine ⟨f * g, ?_, fun x => ?_⟩
    · rw [CategoryTheory.Hom.mul_def]
      infer_instance
    · change u x + v x = _
      rw [hu, hv, MonObj.comp_mul]
      rfl
  neg_mem' := by
    rintro u ⟨f, hf, hu⟩
    refine ⟨f⁻¹, inferInstance, fun x => ?_⟩
    change -(u x) = _
    rw [hu, GrpObj.comp_inv]
    rfl
  mul_mem' := by
    rintro u v ⟨f, hf, hu⟩ ⟨g, hg, hv⟩
    refine ⟨g ≫ f, inferInstance, fun x => ?_⟩
    change u (v x) = _
    rw [hu, hv]
    exact congrArg Additive.ofMul (Category.assoc x.toMul g f)



noncomputable section
variable (A : AbelianVariety k) (K : Type) [Field K] [Algebra k K]
def fieldEnd (f : A.variety ⟶ A.variety) [IsMonHom f] : fieldEndRing A K :=
  ⟨mapFieldPoints (L := K) f, f, inferInstance, fun _ => rfl⟩

theorem fieldPointStable (s : fieldEndRing A K) (x : A.points) :
    ∃ y : A.points, A.extend K y = s.val (A.extend K x) := by
  obtain ⟨f, _, hf⟩ := s.property
  refine ⟨Additive.ofMul (x.toMul ≫ f), ?_⟩
  rw [hf]
  change Additive.ofMul (fieldPointArrow k K ≫ x.toMul ≫ f) =
    Additive.ofMul ((fieldPointArrow k K ≫ x.toMul) ≫ f)
  rw [Category.assoc]

def fieldPointModule : Module (fieldEndRing A K) A.points :=
  stablePointModule (A.extend K) (fieldEndRing A K) (fieldPointStable A K) (A.extend_injective K)

attribute [local instance] fieldPointModule endTensorModule

theorem fieldEndActs (f : A.variety ⟶ A.variety) [IsMonHom f] (x : A.points) :
    rationalTensor A.points (geomPointHom A A f x) =
      rationalTensor (fieldEndRing A K) (fieldEnd A K f) • rationalTensor A.points x := by
  rw [endTensor_smul]
  apply congrArg (rationalTensor A.points)
  apply A.extend_injective K
  refine Eq.trans ?_ (fieldPointStable A K (fieldEnd A K f) x).choose_spec.symm
  exact congrArg Additive.ofMul (Category.assoc (fieldPointArrow k K) x.toMul f).symm

set_option maxHeartbeats 1800000 in
theorem fieldEndFaithful [IsAlgClosed K]
    (div : ∀ n : ℕ, 0 < n → Function.Surjective (fun x : A.pointsOver K => n • x))
    (f g : A.variety ⟶ A.variety) [IsMonHom f] [IsMonHom g]
    (h : rationalTensor (fieldEndRing A K) (fieldEnd A K f) =
      rationalTensor (fieldEndRing A K) (fieldEnd A K g)) : f = g := by
  have eq : fieldEnd A K f = fieldEnd A K g := endTensorInjective (fieldEndRing A K) div h
  let p := pullback.fst A.variety.hom (fieldSpecMap k K)
  have hp : Flat (fieldSpecMap k K) ∧ Surjective (fieldSpecMap k K) := by
    apply (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap k K))).mpr
    change (algebraMap k K).FaithfullyFlat
    exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  obtain ⟨_,_⟩ := hp
  have : EffectiveEpi p := by unfold p; infer_instance
  have : AlgebraicGeometry.IsReduced (pullback A.variety.hom (fieldSpecMap k K)) :=
    reduced_smooth_scheme (pullback.snd A.variety.hom (fieldSpecMap k K))
  have : LocallyOfFiniteType (ambientBase A.variety K).hom := by
    change LocallyOfFiniteType (pullback.snd A.variety.hom (fieldSpecMap k K))
    infer_instance
  apply Over.OverMorphism.ext
  apply (cancel_epi p).mp
  have hd : IsDominant (equalizer.ι (p ≫ f.left) (p ≫ g.left)) := by
    refine ⟨(denseRange_pointSupport (ambientBase A.variety K)).mono ?_⟩
    rintro _ ⟨y,rfl⟩
    let x : A.pointsOver K := Additive.ofMul (ambientForgetPoint y)
    have hh := congrArg (fun t : fieldEndRing A K => (t.val x).toMul.left) eq
    have he : y.left ≫ p ≫ f.left = y.left ≫ p ≫ g.left := by
      rw [← Category.assoc, ← Category.assoc]
      exact hh
    refine ⟨equalizer.lift y.left he (⊥ : PrimeSpectrum K), ?_⟩
    exact congrArg (fun q : Spec (.of K) ⟶ (ambientBase A.variety K).left =>
      q (⊥ : PrimeSpectrum K)) (equalizer.lift_ι y.left he)
  exact ext_of_isDominant_of_isSeparated A.variety.hom
    (by rw [Category.assoc, Category.assoc, Over.w f, Over.w g])
    (equalizer.ι (p ≫ f.left) (p ≫ g.left)) (equalizer.condition _ _)

end
end Q484.Curve
