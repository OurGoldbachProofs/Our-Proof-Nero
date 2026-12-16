import Q484.Geometry.Abelian

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
noncomputable section

variable (A : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]

def baseLift (x : A.pointsOver K) : Spec (.of K) ⟶
    pullback A.variety.hom (fieldSpecMap ℚ K) :=
  pullback.lift x.toMul.left (𝟙 _) (by rw [Over.w, Category.id_comp]; rfl)

@[simp] theorem baseLift_fst (x : A.pointsOver K) :
    baseLift A K x ≫ pullback.fst _ _ = x.toMul.left := by
  simp only [baseLift, pullback.lift_fst]

@[simp] theorem baseLift_snd (x : A.pointsOver K) :
    baseLift A K x ≫ pullback.snd _ _ = 𝟙 _ := by
  simp only [baseLift, pullback.lift_snd]

def baseSupport (x : A.pointsOver K) :
    (pullback A.variety.hom (fieldSpecMap ℚ K) : Scheme) :=
  baseLift A K x (⊥ : PrimeSpectrum K)

def baseTopology : TopologicalSpace (A.pointsOver K) :=
  TopologicalSpace.induced (baseSupport A K) inferInstance

theorem base_continuous (f : A.pointsOver K → A.pointsOver K)
    (g : pullback A.variety.hom (fieldSpecMap ℚ K) ⟶
      pullback A.variety.hom (fieldSpecMap ℚ K))
    (h : ∀ x, baseSupport A K (f x) = g (baseSupport A K x)) :
    letI := baseTopology A K
    Continuous f := by
  letI := baseTopology A K
  have hi : Topology.IsInducing (baseSupport A K) := ⟨rfl⟩
  apply hi.continuous_iff.mpr
  have he : baseSupport A K ∘ f = g ∘ baseSupport A K := funext h
  rw [he]
  exact g.continuous.comp hi.continuous

end
end Q484.Rank

