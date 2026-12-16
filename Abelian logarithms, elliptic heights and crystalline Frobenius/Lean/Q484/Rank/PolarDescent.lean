import Q484.Rank.BaseDescent
import Q484.Geometry.OrbitDense
import Q484.Geometry.Isogeny

namespace Q484.Rank
open Q484.Geometry CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj

variable {K : Type} [Field K] [IsAlgClosed K]

set_option backward.isDefEq.respectTransparency false in
theorem polar_descent (C D : AbelianVariety K) (f : C.variety ⟶ D.variety)
    [IsMonHom f] [Flat f.left] [Surjective f.left] [QuasiCompact f.left]
    [LocallyOfFiniteType f.left]
    [AlgebraicGeometry.IsReduced (pullback f.left f.left : Scheme)]
    (n : ℕ) (u : D.points →+ C.points)
    (hu : ∀ x : C.points, u (Additive.ofMul (x.toMul ≫ f)) = n • x) :
    ∃ g : D.variety ⟶ C.variety, f ≫ g = C.multiplication n ∧
      ∀ y : D.points, Additive.ofMul (y.toMul ≫ g) = u y := by
  let a := pullback.fst f.left f.left
  let b := pullback.snd f.left f.left
  let T := Over.mk (a ≫ C.variety.hom)
  have : LocallyOfFiniteType T.hom := by
    change LocallyOfFiniteType (pullback.fst f.left f.left ≫ C.variety.hom)
    infer_instance
  have hab : a ≫ C.variety.hom = b ≫ C.variety.hom := by
    rw [← Over.w f, ← Category.assoc, ← Category.assoc]
    exact congrArg (fun t => t ≫ D.variety.hom) (pullback.condition (f := f.left) (g := f.left))
  let m := (C.multiplication n).left
  have hm : m ≫ C.variety.hom = C.variety.hom := Over.w (C.multiplication n)
  have he (x : fieldSource K ⟶ T) : x.left ≫ a ≫ m = x.left ≫ b ≫ m := by
    let y : C.points := Additive.ofMul (x ≫ Over.homMk a (show a ≫ C.variety.hom = T.hom from rfl))
    let z : C.points := Additive.ofMul (x ≫ Over.homMk b (show b ≫ C.variety.hom = T.hom from hab.symm))
    have hyz : y.toMul ≫ f = z.toMul ≫ f := by
      apply Over.OverMorphism.ext
      change (x.left ≫ a) ≫ f.left = (x.left ≫ b) ≫ f.left
      rw [Category.assoc, Category.assoc]
      exact congrArg (fun t => x.left ≫ t) (pullback.condition (f := f.left) (g := f.left))
    have hmul : y.toMul ≫ C.multiplication n = z.toMul ≫ C.multiplication n := by
      rw [C.multiplication_apply, C.multiplication_apply, natCast_zsmul, natCast_zsmul,
        ← hu, ← hu, hyz]
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (fun t : fieldSource K ⟶ C.variety => t.left) hmul
  have hd : IsDominant (equalizer.ι (a ≫ m) (b ≫ m)) := by
    refine ⟨(denseRange_pointSupport T).mono ?_⟩
    rintro _ ⟨x, rfl⟩
    refine ⟨equalizer.lift x.left (he x) (⊥ : PrimeSpectrum K), ?_⟩
    exact congrArg (fun t : Spec (.of K) ⟶ T.left => t (⊥ : PrimeSpectrum K))
      (equalizer.lift_ι x.left (he x))
  have h : a ≫ m = b ≫ m := by
    refine ext_of_isDominant_of_isSeparated C.variety.hom ?_ (equalizer.ι (a ≫ m) (b ≫ m))
      (equalizer.condition _ _)
    rw [Category.assoc, Category.assoc, hm, hab]
  obtain ⟨g, hg, _⟩ := descend_effective f.left m h
  have hw : g ≫ C.variety.hom = D.variety.hom := by
    apply (cancel_epi f.left).mp
    rw [← Category.assoc, hg, hm, Over.w]
  let G : D.variety ⟶ C.variety := Over.homMk g hw
  have hG : f ≫ G = C.multiplication n := Over.OverMorphism.ext hg
  refine ⟨G, hG, ?_⟩
  intro y
  obtain ⟨q, hq⟩ := lift_geometric_point f.left y.toMul.left
  have hwq : q ≫ C.variety.hom = 𝟙 _ := by
    rw [← Over.w f, ← Category.assoc, hq]
    exact Over.w y.toMul
  let x : C.points := Additive.ofMul (Over.homMk q hwq)
  have hx : x.toMul ≫ f = y.toMul := Over.OverMorphism.ext hq
  have hy : u y = n • x := by
    have hux := hu x
    rw [hx] at hux
    exact hux
  rw [hy, ← hx, Category.assoc, hG, C.multiplication_apply, natCast_zsmul] <;> rfl

end Q484.Rank
