import Q484.Rank.PowerCoordinates

namespace Q484.Rank
open Q484.Geometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

theorem power_inclusion (A P : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]
    (B : AbelianVariety K) {I : Type} [DecidableEq I]
    (π : I → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
    (h : IsLimit (Fan.mk (f := fun _ : I => A.variety) P.variety π))
    (e : B.variety.left ≅ pullback P.variety.hom (fieldSpecMap ℚ K))
    (he : e.hom ≫ pullback.snd _ _ = B.variety.hom)
    (ha : ∀ x y : B.points, powerBaseEquiv P K B e he (x+y) =
      powerBaseEquiv P K B e he x + powerBaseEquiv P K B e he y)
    (j : I) :
    ∃ a : pullback A.variety.hom (fieldSpecMap ℚ K) ⟶ B.variety.left,
      a ≫ B.variety.hom = pullback.snd _ _ ∧
      ∀ x : A.pointsOver K, baseLift A K x ≫ a =
        ((powerCoordinates A P K B π h e he ha).symm (fun i => if j = i then x else 0)).toMul.left := by
  let d : I → (A.variety ⟶ A.variety) := fun i => if j = i then 𝟙 _ else 1
  let f : A.variety ⟶ P.variety := Fan.IsLimit.lift h d
  let g : pullback A.variety.hom (fieldSpecMap ℚ K) ⟶
      pullback P.variety.hom (fieldSpecMap ℚ K) :=
    pullback.lift (pullback.fst _ _ ≫ f.left) (pullback.snd _ _) (by
      rw [Category.assoc, Over.w, pullback.condition])
  refine ⟨g ≫ e.inv, ?_, ?_⟩
  · rw [Category.assoc, ← he, e.inv_hom_id_assoc]
    exact pullback.lift_snd _ _ _
  intro x
  let y : I → A.pointsOver K := fun i => if j = i then x else 0
  have hy : x.toMul ≫ f = ((powerEquiv A P K π h).symm y).toMul := by
    change x.toMul ≫ Fan.IsLimit.lift h d = Fan.IsLimit.lift h (fun i => (y i).toMul)
    apply Fan.IsLimit.hom_ext h
    intro i
    rw [Category.assoc, Fan.IsLimit.fac, Fan.IsLimit.fac]
    by_cases hi : j = i
    · simp only [d, y, if_pos hi, Category.comp_id]
    · simp only [d, y, if_neg hi]
      exact MonObj.comp_one x.toMul
  change baseLift A K x ≫ g ≫ e.inv =
    baseLift P K ((powerEquiv A P K π h).symm y) ≫ e.inv
  rw [← Category.assoc]
  apply congrArg (fun t => t ≫ e.inv)
  apply pullback.hom_ext
  · rw [Category.assoc, baseLift_fst]
    unfold g
    rw [pullback.lift_fst, ← Category.assoc, baseLift_fst]
    exact congrArg (fun t => t.left) hy
  · rw [Category.assoc, baseLift_snd]
    unfold g
    rw [pullback.lift_snd, baseLift_snd]

end Q484.Rank
