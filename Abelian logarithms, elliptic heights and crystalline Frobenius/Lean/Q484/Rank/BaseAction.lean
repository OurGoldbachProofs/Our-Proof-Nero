import Q484.Rank.BaseSupport
import Q484.Rank.EndRing

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
noncomputable section
variable (A : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]

abbrev baseOver : Over (Spec (.of ℚ)) :=
  Over.mk (pullback.snd A.variety.hom (fieldSpecMap ℚ K) ≫ fieldSpecMap ℚ K)

def baseUniversal : schemePoints A.variety (baseOver A K) :=
  Additive.ofMul (Over.homMk (pullback.fst _ _) pullback.condition)

def baseSecond : baseOver A K ⟶ Over.mk (fieldSpecMap ℚ K) :=
  Over.homMk (pullback.snd _ _) rfl

def baseSection (x : A.pointsOver K) : Over.mk (fieldSpecMap ℚ K) ⟶ baseOver A K :=
  Over.homMk (baseLift A K x) (by
    change baseLift A K x ≫ pullback.snd _ _ ≫ fieldSpecMap ℚ K = fieldSpecMap ℚ K
    rw [← Category.assoc, baseLift_snd, Category.id_comp])

theorem baseUniversal_apply (x : A.pointsOver K) :
    restrictPoints A.variety (baseSection A K x) (baseUniversal A K) = x := by
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  exact baseLift_fst A K x

theorem baseConstant_apply (a x : A.pointsOver K) :
    restrictPoints A.variety (baseSection A K x)
      (restrictPoints A.variety (baseSecond A K) a) = a := by
  have h : baseSection A K x ≫ baseSecond A K = 𝟙 _ := by
    apply Over.OverMorphism.ext
    exact baseLift_snd A K x
  change Additive.ofMul (baseSection A K x ≫ baseSecond A K ≫ a.toMul) = a
  rw [← Category.assoc, h, Category.id_comp]
  rfl

theorem base_evaluation_continuous (u : schemePoints A.variety (baseOver A K)) :
    letI := baseTopology A K
    Continuous (fun x => restrictPoints A.variety (baseSection A K x) u) := by
  let g := pullback.lift u.toMul.left (pullback.snd A.variety.hom (fieldSpecMap ℚ K))
    (Over.w u.toMul)
  apply base_continuous A K _ g
  intro x
  have he : baseLift A K (restrictPoints A.variety (baseSection A K x) u) =
      baseLift A K x ≫ g := by
    apply pullback.hom_ext
    · rw [baseLift_fst, Category.assoc, show g ≫ pullback.fst _ _ = u.toMul.left from
        pullback.lift_fst _ _ _]
      rfl
    · simp only [g, Category.assoc, pullback.lift_snd, baseLift_snd]
  unfold baseSupport
  rw [he]
  rfl

theorem base_translate (a : A.pointsOver K) :
    letI := baseTopology A K
    Continuous (fun x : A.pointsOver K => a + x) := by
  letI := baseTopology A K
  have h := base_evaluation_continuous A K
    (restrictPoints A.variety (baseSecond A K) a + baseUniversal A K)
  simpa only [map_add, baseConstant_apply, baseUniversal_apply] using h

theorem base_neg :
    letI := baseTopology A K
    Continuous (fun x : A.pointsOver K => -x) := by
  letI := baseTopology A K
  have h := base_evaluation_continuous A K (-baseUniversal A K)
  simpa only [map_neg, baseUniversal_apply] using h

theorem base_end_continuous (s : endRing A K) :
    letI := baseTopology A K
    Continuous s.val := by
  letI := baseTopology A K
  obtain ⟨f, _, hf⟩ := s.property
  have h := base_evaluation_continuous A K (Additive.ofMul ((baseUniversal A K).toMul ≫ f))
  have he : (fun x => restrictPoints A.variety (baseSection A K x)
      (Additive.ofMul ((baseUniversal A K).toMul ≫ f))) = ⇑s.val := by
    funext x
    rw [hf]
    change Additive.ofMul (baseSection A K x ≫ (baseUniversal A K).toMul ≫ f) = _
    rw [← Category.assoc]
    exact congrArg (fun z : A.pointsOver K => Additive.ofMul (z.toMul ≫ f))
      (baseUniversal_apply A K x)
  rw [he] at h
  exact h

end
end Q484.Rank
