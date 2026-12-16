import Q484.Rank.PowerCoordinates

namespace Q484.Rank
open Q484.Geometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

theorem power_rational_tuple (A P : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]
    {I : Type} (π : I → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
    (h : IsLimit (Fan.mk (f := fun _ : I => A.variety) P.variety π))
    (v : I → A.points) :
    ∃ z : P.points, powerEquiv A P K π h (P.extend K z) = fun i => A.extend K (v i) := by
  refine ⟨Additive.ofMul (Fan.IsLimit.lift h (fun i => (v i).toMul)), ?_⟩
  funext i
  apply Additive.toMul.injective
  change (fieldPointArrow ℚ K ≫ Fan.IsLimit.lift h (fun i => (v i).toMul)) ≫ π i =
    fieldPointArrow ℚ K ≫ (v i).toMul
  rw [Category.assoc]
  exact congrArg (fun t => fieldPointArrow ℚ K ≫ t) (Fan.IsLimit.fac h (fun j => (v j).toMul) i)

theorem power_dense_of_base (A P : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]
    (B : AbelianVariety K) {I : Type}
    (π : I → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
    (h : IsLimit (Fan.mk (f := fun _ : I => A.variety) P.variety π))
    (e : B.variety.left ≅ pullback P.variety.hom (fieldSpecMap ℚ K))
    (he : e.hom ≫ pullback.snd _ _ = B.variety.hom)
    (ha : ∀ x y : B.points, powerBaseEquiv P K B e he (x+y) =
      powerBaseEquiv P K B e he x + powerBaseEquiv P K B e he y)
    (v : I → A.points) (z : P.points)
    (hz : powerEquiv A P K π h (P.extend K z) = fun i => A.extend K (v i))
    (hd : letI := baseTopology P K
          Dense (AddSubgroup.zmultiples (P.extend K z) : Set (P.pointsOver K))) :
    letI := powerTopology B (powerCoordinates A P K B π h e he ha)
    Dense (AddSubgroup.zmultiples (fun i => A.extend K (v i)) : Set (I → A.pointsOver K)) := by
  letI := schemePointZariski B.variety
  letI := baseTopology P K
  let u := powerCoordinates A P K B π h e he ha
  letI := powerTopology B u
  let b := powerBaseHomeomorph P K B e he
  let f := powerEquiv A P K π h
  have hc : Continuous f := by
    apply (powerInducing B u).continuous_iff.mpr
    have eq : u.symm ∘ f = b.symm := by
      funext y
      change b.symm (f.symm (f y)) = b.symm y
      rw [AddEquiv.symm_apply_apply]
    rw [eq]
    exact b.symm.continuous
  have hsub : f '' (AddSubgroup.zmultiples (P.extend K z) : Set (P.pointsOver K)) ⊆
      (AddSubgroup.zmultiples (fun i => A.extend K (v i)) : Set (I → A.pointsOver K)) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    rw [map_zsmul]
    change f (P.extend K z) = _ at hz
    rw [hz]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n, rfl⟩
  intro y
  apply closure_mono hsub
  apply image_closure_subset_closure_image hc
  exact ⟨f.symm y, hd (f.symm y), f.apply_symm_apply y⟩

end Q484.Rank

