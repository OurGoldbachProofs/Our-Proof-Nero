import Q484.Rank.PolarRealization
import Q484.Rank.Milne
import Q484.Geometry.MonHom

namespace Q484.Rank
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

variable {K : Type} [Field K] {A B D : AbelianVariety K}

private theorem lift_after_cover (f : B.variety ⟶ D.variety)
    [Flat f.left] [Surjective f.left] {T : Over (Spec (.of K))} (x : T ⟶ D.variety) :
    ∃ (U : Over (Spec (.of K))) (a : U ⟶ T) (b : U ⟶ B.variety),
      Epi a.left ∧ a ≫ x = b ≫ f := by
  let U := Over.mk (pullback.fst x.left f.left ≫ T.hom)
  let a : U ⟶ T := Over.homMk (pullback.fst x.left f.left) rfl
  have h : pullback.snd x.left f.left ≫ B.variety.hom = U.hom := by
    change _ = pullback.fst x.left f.left ≫ T.hom
    rw [← Over.w f, ← Over.w x, ← Category.assoc, ← Category.assoc, pullback.condition]
  let b : U ⟶ B.variety := Over.homMk (pullback.snd x.left f.left) h
  refine ⟨U,a,b,?_,Over.OverMorphism.ext (pullback.condition (f := x.left) (g := f.left))⟩
  exact Flat.epi_of_flat_of_surjective (pullback.fst x.left f.left)

private theorem isMonHom_cancel_cover (f : B.variety ⟶ D.variety)
    [IsMonHom f] [Flat f.left] [Surjective f.left] (g : D.variety ⟶ B.variety)
    [IsMonHom (f ≫ g)] : IsMonHom g := by
  apply isMonHom_of_additive
  intro T x y
  obtain ⟨U,a,b,ha,hx⟩ := lift_after_cover f x.toMul
  obtain ⟨V,c,d,hc,hy⟩ := lift_after_cover f (a ≫ y.toMul)
  have h₁ : (c ≫ a) ≫ x.toMul = (c ≫ b) ≫ f := by rw [Category.assoc, hx, Category.assoc]
  have h₂ : (c ≫ a) ≫ y.toMul = d ≫ f := by rw [Category.assoc, hy]
  have he : (c ≫ a) ≫ (x.toMul * y.toMul) ≫ g =
      (c ≫ a) ≫ ((x.toMul ≫ g) * (y.toMul ≫ g)) := by
    rw [← Category.assoc, MonObj.comp_mul, MonObj.comp_mul,
      ← Category.assoc (c ≫ a) x.toMul g, ← Category.assoc (c ≫ a) y.toMul g, h₁, h₂,
      ← MonObj.mul_comp (c ≫ b) d f, Category.assoc _ f g,
      MonObj.mul_comp (c ≫ b) d (f ≫ g), Category.assoc (c ≫ b) f g, Category.assoc d f g]
  apply Over.OverMorphism.ext
  apply (cancel_epi a.left).mp
  apply (cancel_epi c.left).mp
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (fun t : V ⟶ B.variety => t.left) he

variable [IsAlgClosed K]

theorem etale_inverse_multiple (B D : AbelianVariety K) (f : B.variety ⟶ D.variety)
    [IsMonHom f] [IsFinite f.left] [Surjective f.left] [Etale f.left] :
    ∃ (g : D.variety ⟶ B.variety) (m : ℤ), IsMonHom g ∧ m ≠ 0 ∧
      f ≫ g = B.multiplication m := by
  letI := mapPoints_finite_ker B D f
  letI := polar_product_reduced B D f
  obtain ⟨n,u,hn,hu⟩ := inverse_multiple (mapPoints B D f) (mapPoints_surjective B D f)
  obtain ⟨g,hg,_⟩ := polar_descent B D f n u hu
  have : IsMonHom (f ≫ g) := by
    rw [hg]
    apply isMonHom_of_additive
    intro T x y
    rw [B.multiplication_apply, B.multiplication_apply, B.multiplication_apply, smul_add]
    rfl
  exact ⟨g, n, isMonHom_cancel_cover f g, by omega, hg⟩

theorem complement_multiple (B A D : AbelianVariety K)
    (i : B.variety ⟶ A.variety) [IsMonHom i]
    (φ : A.variety ⟶ D.variety) [IsMonHom φ]
    [IsFinite (i ≫ φ).left] [Surjective (i ≫ φ).left] [Etale (i ≫ φ).left] :
    ∃ (g : A.variety ⟶ B.variety) (m : ℤ), IsMonHom g ∧ m ≠ 0 ∧
      i ≫ g = B.multiplication m := by
  obtain ⟨g,m,hg,hm,he⟩ := etale_inverse_multiple B D (i ≫ φ)
  exact ⟨φ ≫ g, m, inferInstance, hm, (Category.assoc i φ g).symm.trans he⟩

end Q484.Rank
