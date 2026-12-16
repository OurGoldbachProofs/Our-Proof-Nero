import Q484.JointCrystal.CurveFieldTorus
import Q484.JointCrystal.CurvePushPoints

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Readout Q484.Mixed

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {G A : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj A] [IsCommMonObj A]
    [GrpObj (schemeTorus K Unit)] [IsCommMonObj (schemeTorus K Unit)]
    (mul : ∀ (F : Type) [CommRing F] [Algebra K F] (x y : Fˣ),
      schemeTorusPoints K F Unit (fun _ => x * y) =
        schemeTorusPoints K F Unit (fun _ => x) * schemeTorusPoints K F Unit (fun _ => y))
    (i : schemeTorus K Unit ⟶ G) [IsMonHom i]

noncomputable def curveTorusInjection (L : Type) [Field L] [Algebra K L]
    (mul : ∀ (F : Type) [CommRing F] [Algebra K F] (x y : Fˣ),
      schemeTorusPoints K F Unit (fun _ => x * y) =
        schemeTorusPoints K F Unit (fun _ => x) * schemeTorusPoints K F Unit (fun _ => y))
    (i : schemeTorus K Unit ⟶ G) [IsMonHom i] : Additive Lˣ →+ fieldRows G L :=
  (mapFieldPoints i).comp (curveFieldEquiv mul L).toAddMonoidHom

theorem curve_torus_injective [Mono i] :
    Function.Injective (curveTorusInjection L mul i) := by
  intro a b h
  apply (curveFieldEquiv mul L).injective
  apply Additive.toMul.injective
  apply (cancel_mono i).mp
  exact congrArg Additive.toMul h

theorem curve_torus_exact (p : G ⟶ A) [IsMonHom p]
    (zero : i ≫ p = 1) (ex : ∀ U (a : U ⟶ G), a ≫ p = 1 → ∃ b, b ≫ i = a)
    {Y : Type} [AddCommGroup Y] (b : fieldRows A L ≃+ Y) (y : fieldRows G L) :
    b (mapFieldPoints p y) = 0 ↔ ∃ z, curveTorusInjection L mul i z = y := by
  rw [map_eq_zero_iff b b.injective]
  constructor
  · intro hy
    exact curve_push_exact p i ex _ (curveFieldEquiv mul L) (AddMonoidHom.mem_ker.mpr hy)
  · rintro ⟨t,rfl⟩
    change Additive.ofMul (((curveFieldEquiv mul L t).toMul ≫ i) ≫ p) = 0
    rw [Category.assoc,zero,MonObj.comp_one]
    rfl

end Q484.JointCrystal
