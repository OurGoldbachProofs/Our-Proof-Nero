import Q484.Mixed.Inclusion
import Q484.Mixed.Blocks

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open Q484.Geometry
noncomputable section

variable {K : Type} [Field K] (A : AbelianVariety K) (T : Type)

/-- An endomorphism over K, with its action on points. -/
structure ProductEnd where
  morphism : productScheme A T ⟶ productScheme A T
  points : ∀ (L : Type) [Field L] [Algebra K L],
    productPoints A T L →+ productPoints A T L
  eval : ∀ (L : Type) [Field L] [Algebra K L] (x : productPoints A T L),
    productSchemePoints A T L x ≫ morphism = productSchemePoints A T L (points L x)

variable {A T}
namespace ProductEnd
variable (f : ProductEnd A T) (L : Type) [Field L] [Algebra K L]

theorem fst (x : productPoints A T L) :
    productSchemePoints A T L x ≫ f.morphism ≫ Limits.prod.fst =
      (f.points L x).1.toMul := by
  rw [← Category.assoc, f.eval]
  exact Limits.prod.lift_fst _ _

theorem snd (x : productPoints A T L) :
    productSchemePoints A T L x ≫ f.morphism ≫ Limits.prod.snd =
      schemeTorusPoints K L T (f.points L x).2.toMul := by
  rw [← Category.assoc, f.eval]
  exact Limits.prod.lift_snd _ _

def torusMap : (T → Lˣ) →* (T → Lˣ) where
  toFun x := (f.points L (0, Additive.ofMul x)).2.toMul
  map_one' := congrArg (fun z : productPoints A T L => z.2.toMul) (map_zero (f.points L))
  map_mul' x y := by
    have e : (0, Additive.ofMul (x * y)) =
        ((0, Additive.ofMul x) : productPoints A T L) + (0, Additive.ofMul y) :=
      Prod.ext (zero_add _).symm rfl
    rw [e, map_add]
    rfl

def blocks : BlockEnd A T where
  aa := inclA A T ≫ f.morphism ≫ Limits.prod.fst
  ta := inclT A T ≫ f.morphism ≫ Limits.prod.fst
  atorus := inclA A T ≫ f.morphism ≫ Limits.prod.snd
  tt := inclT A T ≫ f.morphism ≫ Limits.prod.snd
  aaMap L _ _ := (AddMonoidHom.fst _ _).comp ((f.points L).comp (AddMonoidHom.inl _ _))
  taMap L _ _ := (AddMonoidHom.fst _ _).comp ((f.points L).comp (AddMonoidHom.inr _ _))
  atMap L _ _ := (AddMonoidHom.snd _ _).comp ((f.points L).comp (AddMonoidHom.inl _ _))
  ttMap L _ _ := f.torusMap L
  haa L _ _ x := by
    rw [← Category.assoc, inclA_point]
    exact (f.fst L (x, 0)).symm
  hta L _ _ x := by
    rw [← Category.assoc, inclT_point]
    exact (f.fst L (0, x)).symm
  hat L _ _ x := by
    rw [← Category.assoc, inclA_point]
    exact f.snd L (x, 0)
  htt L _ _ x := by
    rw [← Category.assoc, inclT_point]
    exact f.snd L (0, Additive.ofMul x)

theorem blocks_eval (x : productPoints A T L) : f.blocks.eval x = f.points L x := by
  have e : ((x.1, 0) : productPoints A T L) + (0, x.2) = x :=
    Prod.ext (add_zero _) (zero_add _)
  exact (map_add (f.points L) (x.1, 0) (0, x.2)).symm.trans (congrArg (f.points L) e)

end ProductEnd
end
end Q484.Mixed
