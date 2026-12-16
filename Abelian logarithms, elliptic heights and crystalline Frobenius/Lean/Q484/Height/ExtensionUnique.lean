import Q484.Geometry.Universal

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry
noncomputable section
variable {K : Type} [Field K] {X Y A S T : Over (Spec (.of K))}

private theorem descendExtension (p : X ⟶ A) [EffectiveEpi p.left] (f : X ⟶ Y)
    (hc : ∀ (U : Over (Spec (.of K))) (a b : U ⟶ X),
      a ≫ p = b ≫ p → a ≫ f = b ≫ f) :
    ∃ g : A ⟶ Y, p ≫ g = f := by
  have h : ∀ {W : Scheme.{0}} (a b : W ⟶ X.left),
      a ≫ p.left = b ≫ p.left → a ≫ f.left = b ≫ f.left := by
    intro W a b hab
    have hw : b ≫ X.hom = a ≫ X.hom := by
      rw [← Over.w p, ← Category.assoc, ← Category.assoc, hab]
    let T := Over.mk (a ≫ X.hom)
    let u : T ⟶ X := Over.homMk a rfl
    let v : T ⟶ X := Over.homMk b hw
    exact congrArg (fun t : T ⟶ Y => t.left) (hc T u v (Over.OverMorphism.ext hab))
  let g := EffectiveEpi.desc p.left f.left h
  have hg : p.left ≫ g = f.left := EffectiveEpi.fac _ _ h
  have hw : g ≫ Y.hom = A.hom := by
    apply (cancel_epi p.left).mp
    rw [← Category.assoc, hg, Over.w f, Over.w p]
  exact ⟨Over.homMk g hw, Over.OverMorphism.ext hg⟩

variable [GrpObj X] [IsCommMonObj X] [GrpObj Y] [IsCommMonObj Y]
  [GrpObj A] [IsCommMonObj A] [GrpObj T] [IsCommMonObj T]

private def extensionPoints (f : X ⟶ Y) [IsMonHom f] (U : Over (Spec (.of K))) :
    schemePoints X U →+ schemePoints Y U where
  toFun x := Additive.ofMul (x.toMul ≫ f)
  map_zero' := congrArg Additive.ofMul (MonObj.one_comp (X := U) f)
  map_add' x y := congrArg Additive.ofMul (MonObj.mul_comp x.toMul y.toMul f)

private theorem extension_fibre (i : S ⟶ X) (p : X ⟶ A) [IsMonHom p]
    (f g : X ⟶ Y) [IsMonHom f] [IsMonHom g]
    (src : ∀ U (a : U ⟶ X), a ≫ p = 1 → ∃ b, b ≫ i = a)
    (kernel : i ≫ f = i ≫ g)
    (U : Over (Spec (.of K))) (a b : U ⟶ X) (hab : a ≫ p = b ≫ p) :
    a ≫ (f / g) = b ≫ (f / g) := by
  have hk := map_sub (extensionPoints p U) (Additive.ofMul a) (Additive.ofMul b)
  change Additive.ofMul ((a / b) ≫ p) = Additive.ofMul (a ≫ p) - Additive.ofMul (b ≫ p) at hk
  rw [hab, sub_self] at hk
  obtain ⟨v,hv⟩ := src U (a/b) (congrArg Additive.toMul hk)
  have he : extensionPoints f U (Additive.ofMul a - Additive.ofMul b) =
      extensionPoints g U (Additive.ofMul a - Additive.ofMul b) := by
    change Additive.ofMul ((a / b) ≫ f) = Additive.ofMul ((a / b) ≫ g)
    rw [← hv, Category.assoc, Category.assoc, kernel]
  rw [map_sub, map_sub] at he
  have hd (c : U ⟶ X) : Additive.ofMul (c ≫ (f / g)) =
      extensionPoints f U (Additive.ofMul c) - extensionPoints g U (Additive.ofMul c) :=
    map_sub (restrictPoints Y c) (Additive.ofMul f) (Additive.ofMul g)
  apply Additive.ofMul.injective
  rw [hd,hd, ← sub_eq_zero]
  calc
    _ = (extensionPoints f U (Additive.ofMul a) - extensionPoints f U (Additive.ofMul b)) -
        (extensionPoints g U (Additive.ofMul a) - extensionPoints g U (Additive.ofMul b)) := by abel
    _ = 0 := sub_eq_zero.mpr he

theorem extension_unique (i : S ⟶ X) (j : T ⟶ Y) [Mono j] [IsMonHom j]
    (p : X ⟶ A) (q : Y ⟶ A) [EffectiveEpi p.left] [IsMonHom p] [IsMonHom q]
    (f g : X ⟶ Y) [IsMonHom f] [IsMonHom g]
    (src : ∀ U (a : U ⟶ X), a ≫ p = 1 → ∃ b, b ≫ i = a)
    (dst : ∀ U (a : U ⟶ Y), a ≫ q = 1 → ∃ b, b ≫ j = a)
    (rigid : ∀ t : A ⟶ T, (1 : fieldSource K ⟶ A) ≫ t = 1 → t = 1)
    (kernel : i ≫ f = i ≫ g) (quotient : f ≫ q = g ≫ q) : f = g := by
  obtain ⟨d,hd⟩ := descendExtension p (f/g) (extension_fibre i p f g src kernel)
  have hq := map_sub (extensionPoints q X) (Additive.ofMul f) (Additive.ofMul g)
  change Additive.ofMul ((f / g) ≫ q) = Additive.ofMul (f ≫ q) - Additive.ofMul (g ≫ q) at hq
  rw [quotient,sub_self] at hq
  have hzero : d ≫ q = 1 := by
    apply Over.OverMorphism.ext
    apply (cancel_epi p.left).mp
    have h : p ≫ (d ≫ q) = p ≫ (1 : A ⟶ A) := by
      rw [← Category.assoc, hd]
      exact (congrArg Additive.toMul hq).trans
        (congrArg Additive.toMul (map_zero (restrictPoints A p))).symm
    exact congrArg (fun u : X ⟶ A => u.left) h
  obtain ⟨t,ht⟩ := dst A d hzero
  have ho : (1 : fieldSource K ⟶ A) ≫ t = 1 := by
    apply (cancel_mono j).mp
    rw [Category.assoc, ht, MonObj.one_comp j, ← MonObj.one_comp (X := fieldSource K) p,
      Category.assoc, hd]
    have h := map_sub (restrictPoints Y (1 : fieldSource K ⟶ X)) (Additive.ofMul f) (Additive.ofMul g)
    change Additive.ofMul ((1 : fieldSource K ⟶ X) ≫ (f/g)) =
      Additive.ofMul ((1 : fieldSource K ⟶ X) ≫ f) - Additive.ofMul ((1 : fieldSource K ⟶ X) ≫ g) at h
    rw [MonObj.one_comp f, MonObj.one_comp g, sub_self] at h
    exact congrArg Additive.toMul h
  rw [rigid t ho, MonObj.one_comp j] at ht
  apply div_eq_one.mp
  rw [← hd, ← ht]
  exact congrArg Additive.toMul (map_zero (restrictPoints Y p))

end
end Q484.Height
