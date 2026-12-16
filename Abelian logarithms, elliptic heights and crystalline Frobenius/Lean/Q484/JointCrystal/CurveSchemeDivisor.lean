import Q484.JointCrystal.CurveProductTrivial
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height Q484.Readout

attribute [local instance] curve_multiply_hom
variable {L : Type} [Field L] {G X T : Over (Spec (.of L))}
    [GrpObj G] [IsCommMonObj G] [GrpObj X] [IsCommMonObj X]
    [GrpObj T] [IsCommMonObj T] (A : AbelianVariety L) (N : ℕ)
    [GrpObj (A.variety ⨯ T)] [IsCommMonObj (A.variety ⨯ T)]
    [IsMonHom (prod.fst : A.variety ⨯ T ⟶ A.variety)]
    [IsMonHom (prod.snd : A.variety ⨯ T ⟶ T)]
    (p : G ⟶ A.variety) [IsMonHom p]
    (u : X ⟶ G) (v : X ⟶ A.variety) [IsMonHom u] [IsMonHom v]
    (sq : IsPullback u v p (A.multiplication (N : ℤ)))
    (e : X ≅ A.variety ⨯ T) [IsMonHom e.hom]
    (b : Additive Lˣ ≃+ fieldRows T L)

set_option maxHeartbeats 2000000 in
noncomputable def curveSchemeDivisor [Finite (killedBy N (fieldRows A.variety L))]
    (i : T ⟶ G) [IsMonHom i] [Mono i]
    (h : e.hom ≫ prod.fst = v)
    (hk : prod.lift (1 : T ⟶ A.variety) (𝟙 T) ≫ e.inv ≫ u = i)
    (t : fieldRows A.variety L)
    (w : killedBy N (fieldRows A.variety L) → killedBy N (Additive Lˣ))
    (r : fieldRows A.variety L → fieldRows G L) (g : fieldRows A.variety L → Lˣ)
    (trivial : ∀ z : fieldRows A.variety L, ¬ (N • z = t ∨ N • z = 0) →
      r (N • z) = ((curveProductTrivial A N p u v sq e b).symm (z,0)).val.2 +
        mapFieldPoints i (b (Additive.ofMul (g z))))
    (ratio : ∀ a : killedBy N (fieldRows A.variety L), ∀ z : fieldRows A.variety L,
      ¬ (N • z = t ∨ N • z = 0) → (w a).val.toMul = g z / g (z + a.val)) :
    CurveRationalFrame N (mapFieldPoints p) (curveProductTrivial A N p u v sq e b) w :=
  curve_divisor_frame N (mapFieldPoints p) _ w t ((mapFieldPoints i).comp b.toAddMonoidHom)
    (by
      intro x y hxy
      apply b.injective
      apply Additive.toMul.injective
      apply (cancel_mono i).mp
      exact congrArg Additive.toMul hxy) (curve_product_trivial_base A N p u v sq e b h)
    (curve_product_trivial_kernel A N p u v sq e b i hk) r g trivial ratio

end Q484.JointCrystal

