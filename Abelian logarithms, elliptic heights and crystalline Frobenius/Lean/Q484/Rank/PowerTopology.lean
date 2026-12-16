import Q484.Geometry.Density
import Q484.Geometry.AbelianTopology
import Q484.Geometry.Statement

namespace Q484.Rank
open Q484.Geometry TopologicalSpace
open scoped CategoryTheory.MonObj
noncomputable section

variable {K : Type} [Field K] {ι₁ P : Type*} [AddCommGroup P]
  (B : AbelianVariety K) (e : B.points ≃+ (ι₁ → P))

attribute [local instance] schemePointZariski

/-- Pull back the Zariski topology of the whole power along the coordinate
identification. No topology on the individual factor is needed. -/
abbrev powerTopology : TopologicalSpace (ι₁ → P) :=
  TopologicalSpace.induced e.symm (schemePointZariski B.variety)

theorem powerInducing :
    letI := powerTopology B e
    Topology.IsInducing e.symm := by
  letI := powerTopology B e
  exact ⟨rfl⟩

theorem powerTranslate :
    letI := powerTopology B e
    ∀ a : ι₁ → P, Continuous (fun y : ι₁ → P => a + y) := by
  letI := powerTopology B e
  intro a
  apply (powerInducing B e).continuous_iff.mpr
  simpa only [Function.comp_def, map_add] using
    (pointTranslation_continuous B.variety (e.symm a)).comp (powerInducing B e).continuous

theorem powerNeg :
    letI := powerTopology B e
    Continuous (fun y : ι₁ → P => -y) := by
  letI := powerTopology B e
  apply (powerInducing B e).continuous_iff.mpr
  simpa only [Function.comp_def, map_neg] using
    (pointNegation_continuous B.variety).comp (powerInducing B e).continuous

theorem powerNoetherian :
    letI := powerTopology B e
    NoetherianSpace (ι₁ → P) := by
  letI := powerTopology B e
  letI := B.noetherian_points
  exact (powerInducing B e).noetherianSpace

theorem powerDenseTransfer (x : ι₁ → P)
    (hd : letI := powerTopology B e
          Dense (AddSubgroup.zmultiples x : Set (ι₁ → P))) :
    B.cyclicDense (e.symm x) := by
  letI := powerTopology B e
  intro y
  have hsub : e.symm '' (AddSubgroup.zmultiples x : Set (ι₁ → P)) ⊆
      (AddSubgroup.zmultiples (e.symm x) : Set B.points) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n, (map_zsmul e.symm n x).symm⟩
  apply closure_mono hsub
  apply image_closure_subset_closure_image (powerInducing B e).continuous
  exact ⟨e y, hd (e y), e.symm_apply_apply y⟩

theorem powerCyclicDense [Fintype ι₁] [DecidableEq ι₁]
    {D V : Type*} [DivisionRing D] [CharZero D] [AddCommGroup V] [Module D V]
    (x : ι₁ → P) (r : P →+ V) (hi : LinearIndependent D (fun i => r (x i)))
    (maps : AddSubgroup ((ι₁ → P) →+ P))
    (hproj : ∀ i, detectorProjection i ∈ maps)
    (hsurj : ∀ n : ℕ, 0 < n → Function.Surjective (fun z : P => n • z))
    (components : ∀ f ∈ maps, ∀ i, ∃ d : D,
      (rowComponent f i ≠ 0 → d ≠ 0) ∧ ∀ z, r (rowComponent f i z) = d • r z)
    (hsplit : letI := powerTopology B e
              let C := componentIn (pointClosure (AddSubgroup.zmultiples x)
                (powerTranslate B e) (powerNeg B e)) (powerTranslate B e) (powerNeg B e)
              C ≠ ⊤ → ∃ (n : ℕ) (q : (ι₁ → P) →+ (ι₁ → P)), 0 < n ∧
                (∀ i, (detectorProjection i).comp q ∈ maps) ∧
                (∀ y, q y ∈ C) ∧ (∀ y ∈ C, q y = n • y)) :
    B.cyclicDense (e.symm x) := by
  letI := powerTopology B e
  letI := powerNoetherian B e
  exact powerDenseTransfer B e x (dense_of_independent (powerTranslate B e)
    (powerNeg B e) x r hi maps hproj hsurj components hsplit)

end
end Q484.Rank
