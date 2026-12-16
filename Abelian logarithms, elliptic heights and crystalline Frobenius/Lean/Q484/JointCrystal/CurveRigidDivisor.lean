import Q484.JointCrystal.CurveRigidProductPull
import Q484.JointCrystal.CurveSchemeDivisor
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height Q484.Readout
attribute [local instance] curve_multiply_hom

variable {L : Type} [Field L] {G X T : Over (Spec (.of L))}
    [GrpObj X] [IsCommMonObj X]
    [GrpObj G] [IsCommMonObj G] [GrpObj T] [IsCommMonObj T] [IsAffine T.left]
    (A : AbelianVariety L) (N : ℕ)
    [GrpObj (A.variety ⨯ T)] [IsCommMonObj (A.variety ⨯ T)]
    [IsMonHom (prod.fst : A.variety ⨯ T ⟶ A.variety)]
    [IsMonHom (prod.snd : A.variety ⨯ T ⟶ T)]
    (p : G ⟶ A.variety) [IsMonHom p]
    (u : X ⟶ G) (v : X ⟶ A.variety) [IsMonHom u] [IsMonHom v]
    (sq : IsPullback u v p (A.multiplication (N : ℤ)))
    (sections : curveHasSections p)
    (a : T ⟶ G) [IsMonHom a] (i : T ⟶ X)
    (ka : ∀ U (z : U ⟶ G), z ≫ p = 1 → ∃ t, t ≫ a = z)
    (hi : i ≫ u = a) (hj : i ≫ v = 1)
    (e : X ≅ A.variety ⨯ T) (he : e.hom ≫ prod.fst = v)
    (shift : ∀ U (x : U ⟶ X) (t : U ⟶ T),
      (x * (t ≫ i)) ≫ e.hom = (x ≫ e.hom) * (t ≫ prod.lift (1 : T ⟶ A.variety) (𝟙 T)))
    (norm : (1 : fieldSource L ⟶ X) ≫ e.hom = 1)

include sq sections ka hi hj he shift norm in
set_option maxHeartbeats 2200000 in
theorem curve_rigid_divisor [Mono a] [Finite (killedBy N (fieldRows A.variety L))]
    (b : Additive Lˣ ≃+ fieldRows T L)
    (t : fieldRows A.variety L)
    (w : killedBy N (fieldRows A.variety L) → killedBy N (Additive Lˣ))
    (r : fieldRows A.variety L → fieldRows G L) (g : fieldRows A.variety L → Lˣ)
    (trivial : ∀ z : fieldRows A.variety L, ¬ (N • z = t ∨ N • z = 0) →
      r (N • z) = Additive.ofMul ((prod.lift z.toMul (1 : Over.mk (fieldSpecMap L L) ⟶ T) ≫
        e.inv) ≫ u) + mapFieldPoints a (b (Additive.ofMul (g z))))
    (ratio : ∀ c : killedBy N (fieldRows A.variety L), ∀ z : fieldRows A.variety L,
      ¬ (N • z = t ∨ N • z = 0) → (w c).val.toMul = g z / g (z + c.val)) :
    ∃ ψ : nPullback N (mapFieldPoints (L := L) p) ≃+ (fieldRows A.variety L × Additive Lˣ),
      (∀ x, (ψ x).1 = nPullbackPr N (mapFieldPoints p) x) ∧
        Nonempty (CurveRationalFrame N (mapFieldPoints p) ψ w) := by
  obtain ⟨hm,hk⟩ := curve_rigid_product_pull A N p u v sq sections a i ka hi hj e he shift norm
  letI := hm
  refine ⟨curveProductTrivial A N p u v sq e b,curve_product_trivial_base A N p u v sq e b he,
    ⟨curveSchemeDivisor A N p u v sq e b a he hk t w r g ?_ ratio⟩⟩
  intro z hz
  have h0 : b 0 = 0 := map_zero b
  change r (N • z) = Additive.ofMul ((prod.lift z.toMul (b 0).toMul ≫ e.inv) ≫ u) + _
  rw [h0]
  exact trivial z hz

end Q484.JointCrystal
