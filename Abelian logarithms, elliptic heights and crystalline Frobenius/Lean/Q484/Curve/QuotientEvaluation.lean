import Q484.Curve.ExactEvaluation
import Q484.Rank.PolarRealization
import Q484.Rank.Milne
import Q484.Geometry.LogAbelian

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank MvPolynomial Module
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K]

theorem quotient_points_surjective (A Q : AbelianVariety K) (q : A.variety ⟶ Q.variety)
    [IsMonHom q] [LocallyOfFiniteType q.left] [Surjective q.left] :
    Function.Surjective (mapPoints A Q q) := by
  intro y
  obtain ⟨g,hg⟩ := lift_geometric_point q.left y.toMul.left
  have hw : g ≫ A.variety.hom = 𝟙 _ := by
    rw [← Over.w q, ← Category.assoc, hg]
    exact Over.w y.toMul
  refine ⟨Additive.ofMul (Over.homMk g hw), ?_⟩
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  exact hg

omit [IsAlgClosed K] in
private theorem quotient_product_smooth (X Y : Over (Spec (.of K)))
    [Smooth X.hom] [Smooth Y.hom] : Smooth (X ⊗ Y).hom := by
  let i : X ⊗ Y ≅ Limits.prod X Y :=
    (tensorProductIsBinaryProduct X Y).conePointUniqueUpToIso (Limits.limit.isLimit _)
  have e : (Limits.prod X Y).hom = (Over.prodLeftIsoPullback X Y).hom ≫
      Limits.pullback.fst X.hom Y.hom ≫ X.hom := by
    rw [← Category.assoc, Over.prodLeftIsoPullback_hom_fst, Over.w]
  rw [← Over.w i.hom, e]
  infer_instance

private theorem quotient_group_of_mul {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {M N : C} [GrpObj M] [GrpObj N] (f : M ⟶ N)
    (hm : μ[M] ≫ f = (f ⊗ₘ f) ≫ μ[N]) : IsMonHom f := by
  have h : ∀ {X : C} (x y : X ⟶ M), (x * y) ≫ f = (x ≫ f) * (y ≫ f) := by
    intro X x y
    rw [Hom.mul_def, Category.assoc, hm, lift_map_assoc, Hom.mul_def]
  refine ⟨?_, hm⟩
  have hh := h (1 : 𝟙_ C ⟶ M) 1
  rw [one_mul] at hh
  have ho : (1 : 𝟙_ C ⟶ M) ≫ f = 1 :=
    mul_left_cancel (hh.symm.trans (mul_one _).symm)
  simpa only [Hom.one_def, toUnit_unique (toUnit (𝟙_ C)) (𝟙 _), Category.id_comp] using ho

theorem quotient_group_of_points (B C : AbelianVariety K) (g : B.variety ⟶ C.variety)
    (u : B.points →+ C.points) (hu : ∀ y : B.points, Additive.ofMul (y.toMul ≫ g) = u y) :
    IsMonHom g := by
  have hsmooth := quotient_product_smooth B.variety B.variety
  have hred := reduced_smooth_scheme (B.variety ⊗ B.variety).hom
  apply quotient_group_of_mul
  let a := μ[B.variety] ≫ g
  let b := (g ⊗ₘ g) ≫ μ[C.variety]
  change a = b
  apply Over.OverMorphism.ext
  have hdom : IsDominant (Limits.equalizer.ι a.left b.left) := by
    refine ⟨(denseRange_pointSupport (B.variety ⊗ B.variety)).mono ?_⟩
    rintro _ ⟨x, rfl⟩
    have hx : x ≫ a = x ≫ b := by
      let y : B.points := Additive.ofMul (x ≫ fst _ _)
      let z : B.points := Additive.ofMul (x ≫ snd _ _)
      have hh := map_add u y z
      rw [← hu, ← hu, ← hu] at hh
      have he := congrArg Additive.toMul hh
      change ((x ≫ fst _ _) * (x ≫ snd _ _)) ≫ g =
        ((x ≫ fst _ _) ≫ g) * ((x ≫ snd _ _) ≫ g) at he
      rw [Hom.mul_def, Hom.mul_def, lift_comp_fst_snd, ← lift_map_assoc,
        lift_comp_fst_snd, Category.assoc] at he
      exact he
    have he : x.left ≫ a.left = x.left ≫ b.left := congrArg (fun z => z.left) hx
    refine ⟨Limits.equalizer.lift x.left he (⊥ : PrimeSpectrum K), ?_⟩
    exact congrArg (fun l : Spec (.of K) ⟶ (B.variety ⊗ B.variety).left =>
      l (⊥ : PrimeSpectrum K)) (Limits.equalizer.lift_ι x.left he)
  exact ext_of_isDominant_of_isSeparated C.variety.hom
    ((Over.w a).trans (Over.w b).symm)
    (Limits.equalizer.ι a.left b.left) (Limits.equalizer.condition _ _)

set_option backward.isDefEq.respectTransparency false in
theorem quotient_isogeny_inverse (C B : AbelianVariety K) (π : C.variety ⟶ B.variety)
    [IsMonHom π] [IsFinite π.left] [Surjective π.left] [Etale π.left] :
    ∃ (n : ℕ) (g : B.variety ⟶ C.variety) (u : B.points →+ C.points),
      0 < n ∧ IsMonHom g ∧ π ≫ g = C.multiplication n ∧
      (∀ y : B.points, Additive.ofMul (y.toMul ≫ g) = u y) ∧
      (∀ y, mapPoints C B π (u y) = n • y) := by
  have hfin := mapPoints_finite_ker C B π
  have onto := mapPoints_surjective C B π
  obtain ⟨n,u,hn,hu⟩ := inverse_multiple (mapPoints C B π) onto
  have hprod := polar_product_reduced C B π
  obtain ⟨g,hg,hgu⟩ := polar_descent C B π n u hu
  refine ⟨n,g,u,hn,quotient_group_of_points B C g u hgu,hg,hgu,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := onto y
  rw [hu, map_nsmul]

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {L : Type} [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [Algebra K L]
    {a d b : ℕ} {J : Type} [Fintype J]

set_option maxHeartbeats 1000000 in
theorem quotient_evaluation_test (A B Q : AbelianVariety K)
    (q : A.variety ⟶ Q.variety) [IsMonHom q] [LocallyOfFiniteType q.left] [Surjective q.left]
    (f : B.variety ⟶ Q.variety) [IsMonHom f]
    (C : A.parameters (Fin a)) (hc : A.goodParameters C)
    (D : B.parameters (Fin d)) (hd : B.goodParameters D)
    (E : Q.parameters (Fin b)) (he : Q.goodParameters E)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (logA : A.points →+ (Fin a → L)) (ha : A.normalizedLog p C logA)
    (logB : B.points →+ (Fin d → L)) (hb : B.normalizedLog p D logB)
    (logQ : Q.points →+ (Fin b → L)) (hq : Q.normalizedLog p E logQ)
    (Γ : AddSubgroup A.points) (P : B.points) (hx : AlgebraicIndependent K (logB P))
    (M : Matrix (Fin b) J (MvPolynomial (Fin d) K)) :
    let dq := Matrix.toLin' ((A.trivialExtension.coordinateMatrix C
      (A.trivial_goodParameters C hc) (E.pull q (MonObj.one_comp (X := fieldSource K) q))).map
      (algebraMap K L))
    let df := B.trivialExtension.coordinateMatrix D (B.trivial_goodParameters D hd)
      (E.pull f (MonObj.one_comp (X := fieldSource K) f))
    LinearMap.ker dq ≤ Submodule.span L (logA '' (Γ : Set A.points)) →
    (Submodule.span L (logA '' (Γ : Set A.points))).map dq = columnsAt M (logB P) →
    (rationalTensor Q.points (mapPoints B Q f P) ∈ Submodule.span ℚ
      (rationalTensor Q.points '' (mapPoints A Q q '' logPreimage Γ logA L)) ↔
      ∀ y : Fin d → K, finrank K (columnsAt M y) = finrank L (columnsAt M (logB P)) →
        Matrix.toLin' df y ∈ columnsAt M y) := by
  intro dq df ker base
  rw [quotient_log_span Γ logA _ (quotient_points_surjective A Q q) logQ dq
    (A.normalizedLog_natural Q q C hc E he p logA ha logQ hq) ker, base, rationalLift_apply]
  have nat : logQ (mapPoints B Q f P) = Matrix.toLin' (df.map (algebraMap K L)) (logB P) :=
    B.normalizedLog_natural Q f D hd E he p logB hb logQ hq P
  rw [nat]
  let v : Fin b → MvPolynomial (Fin d) K := fun i =>
    ∑ j, MvPolynomial.C (df i j) * MvPolynomial.X j
  change ((fun i => ∑ j, algebraMap K L (df i j) * logB P j) ∈ columnsAt M (logB P) ↔
    ∀ y : Fin d → K, finrank K (columnsAt M y) = finrank L (columnsAt M (logB P)) →
      (fun i => ∑ j, df i j * y j) ∈ columnsAt M y)
  simpa [v]
    using polynomial_column_test M hx v

end
end Q484.Curve




