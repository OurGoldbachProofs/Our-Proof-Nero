import Q484.Rank.BaseAction

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

private theorem group_map_of_mul {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {M : C} [GrpObj M] (f : M ⟶ M)
    (hm : μ[M] ≫ f = (f ⊗ₘ f) ≫ μ[M]) : IsMonHom f := by
  have h : ∀ {X : C} (x y : X ⟶ M), (x * y) ≫ f = (x ≫ f) * (y ≫ f) := by
    intro X x y
    rw [Hom.mul_def, Category.assoc, hm, lift_map_assoc, Hom.mul_def]
  refine ⟨?_, hm⟩
  have hh := h (1 : 𝟙_ C ⟶ M) 1
  rw [one_mul] at hh
  have ho : (1 : 𝟙_ C ⟶ M) ≫ f = 1 := by
    exact mul_left_cancel (hh.symm.trans (mul_one _).symm)
  simpa only [Hom.one_def, toUnit_unique (toUnit (𝟙_ C)) (𝟙 _), Category.id_comp] using ho

theorem isMonHom_of_points (A : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]
    [AlgebraicGeometry.IsReduced (A.variety ⊗ A.variety).left]
    (hd : Dense (Set.range (fun x : Over.mk (fieldSpecMap ℚ K) ⟶ A.variety ⊗ A.variety =>
      x.left (⊥ : PrimeSpectrum K))))
    (f : A.variety ⟶ A.variety)
    (h : ∀ x y : A.pointsOver K, (x.toMul * y.toMul) ≫ f =
      (x.toMul ≫ f) * (y.toMul ≫ f)) : IsMonHom f := by
  apply group_map_of_mul
  let u := μ[A.variety] ≫ f
  let v := (f ⊗ₘ f) ≫ μ[A.variety]
  change u = v
  apply Over.OverMorphism.ext
  have hdom : IsDominant (Limits.equalizer.ι u.left v.left) := by
    refine ⟨hd.mono ?_⟩
    rintro _ ⟨x, rfl⟩
    have hx : x ≫ u = x ≫ v := by
      have hh := h (Additive.ofMul (x ≫ fst _ _)) (Additive.ofMul (x ≫ snd _ _))
      change ((x ≫ fst _ _) * (x ≫ snd _ _)) ≫ f =
        ((x ≫ fst _ _) ≫ f) * ((x ≫ snd _ _) ≫ f) at hh
      rw [Hom.mul_def, Hom.mul_def, lift_comp_fst_snd, ← lift_map_assoc,
        lift_comp_fst_snd, Category.assoc] at hh
      exact hh
    have he : x.left ≫ u.left = x.left ≫ v.left := congrArg (fun z => z.left) hx
    refine ⟨Limits.equalizer.lift x.left he (⊥ : PrimeSpectrum K), ?_⟩
    exact congrArg (fun g : Spec (.of K) ⟶ (A.variety ⊗ A.variety).left =>
      g (⊥ : PrimeSpectrum K)) (Limits.equalizer.lift_ι x.left he)
  exact ext_of_isDominant_of_isSeparated A.variety.hom
    ((Over.w u).trans (Over.w v).symm)
    (Limits.equalizer.ι u.left v.left) (Limits.equalizer.condition _ _)

end Q484.Rank
