import Q484.Tubes.ProjectivePull

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
namespace Q484.FourierCut
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem projective_refinement {K : Type} [Field K] {Idx : Type}
    {X : Over (Spec (.of K))} (e : X.left ⟶ space Idx K) :
    ∃ (T : X.left → Over (Spec (.of K))) (j : ∀ i, T i ⟶ X) (m : X.left → Idx)
      (_ha : ∀ i, IsAffine (T i).left) (ho : ∀ i, IsOpenImmersion (j i).left),
      letI := ho
      (∀ i : X.left, i ∈ (j i).left ''ᵁ ⊤) ∧
      ∀ i, (j i).left ''ᵁ ⊤ ≤ e ⁻¹ᵁ U K (m i) := by
  classical
  have hm (i : X.left) : ∃ a : Idx, e i ∈ U K a := by
    apply TopologicalSpace.Opens.mem_iSup.mp
    rw [cover]
    trivial
  choose m hm using hm
  let W : X.left → X.left.Opens := fun i => e ⁻¹ᵁ U K (m i)
  let Y : X.left → Scheme := fun i => (W i).toScheme
  let p : ∀ i : X.left, Y i := fun i => ⟨i, hm i⟩
  let a := fun i => (Y i).affineCover.idx (p i)
  let f := fun i => (Y i).affineCover.f (a i) ≫ (W i).ι
  let T : X.left → Over (Spec (.of K)) := fun i => Over.mk (f i ≫ X.hom)
  let j : ∀ i, T i ⟶ X := fun i => Over.homMk (f i) rfl
  have ha : ∀ i, IsAffine (T i).left := fun i => Scheme.isAffine_affineCover (Y i) (a i)
  have ho : ∀ i, IsOpenImmersion (j i).left := by
    intro i
    change IsOpenImmersion ((Y i).affineCover.f (a i) ≫ (W i).ι)
    infer_instance
  refine ⟨T, j, m, ha, ho, ?_, ?_⟩
  · intro i
    obtain ⟨z, hz⟩ := (Y i).affineCover.covers (p i)
    exact ⟨z, trivial, congrArg (fun y : Y i => (W i).ι y) hz⟩
  · intro i y hy
    obtain ⟨z, _, rfl⟩ := hy
    exact ((Y i).affineCover.f (a i) z).property

end
end Q484.FourierCut
