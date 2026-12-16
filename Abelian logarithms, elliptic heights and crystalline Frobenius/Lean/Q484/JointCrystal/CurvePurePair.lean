import Q484.JointCrystal.CurvePureTower
import Q484.JointCrystal.CurvePureAction

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine Q484.Geometry Q484.Readout
attribute [local instance] primeFact
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {D E : WeierstrassCurve.Affine K}

theorem curveTowerPair (M : Type) [Field M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] [Normal K M]
    (B C : Over (Spec (.of K))) [GrpObj B] [IsCommMonObj B] [GrpObj C] [IsCommMonObj C]
    (N : ℕ) (hn : N ≠ 0) (d : CurveBetti D L) (e : CurveBetti E L)
    (ontoB : Function.Surjective (torsionProjection N (towerPoints K M L B)))
    (ontoC : Function.Surjective (torsionProjection N (towerPoints K M L C)))
    (b₀ : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (D.baseChange L))
    (b₁ : schemePoints C (Over.mk (fieldSpecMap K L)) ≃+ Point (E.baseChange L))
    (hb₀ : letI := weierstrassAction D L
           ∀ (g : L ≃ₐ[K] L) y, b₀ (g • y) = g • b₀ y)
    (hb₁ : letI := weierstrassAction E L
           ∀ (g : L ≃ₐ[K] L) y, b₁ (g • y) = g • b₁ y) :
    ∃ (β : killedBy N (schemePoints B (Over.mk (fieldSpecMap K M))) ≃+ ZMod N × ZMod N)
      (β₁ : killedBy N (schemePoints C (Over.mk (fieldSpecMap K M))) ≃+ ZMod N × ZMod N),
      (∀ z, β z = d.basis N hn (torsionProjection N (b₀.toAddMonoidHom.comp (towerPoints K M L B)) z)) ∧
      (∀ z, β₁ z = e.basis N hn (torsionProjection N (b₁.toAddMonoidHom.comp (towerPoints K M L C)) z)) ∧
      ∀ (p : Nat.Primes) (h : p.val ∣ N) (g : L ≃ₐ[K] L)
        (A : Matrix (Fin 2) (Fin 2) (ZMod p.val)),
        (∀ S T, curveDoublePure D E p (d.basis p.val p.property.ne_zero)
          (e.basis p.val p.property.ne_zero) g (S,T) = (S,A*T)) →
        ∀ X : PureCopies (ZMod N),
          (doublePure N β β₁ (g.restrictNormal M) X).1.map (ZMod.castHom h (ZMod p.val)) =
            X.1.map (ZMod.castHom h (ZMod p.val)) ∧
          (doublePure N β β₁ (g.restrictNormal M) X).2.map (ZMod.castHom h (ZMod p.val)) =
            A * X.2.map (ZMod.castHom h (ZMod p.val)) := by
  letI := weierstrassAction D L
  letI := weierstrassAction E L
  obtain ⟨β,hβ,actB⟩ := curveTowerBasis M B N hn d ontoB b₀ hb₀
  obtain ⟨β₁,hβ₁,actC⟩ := curveTowerBasis M C N hn e ontoC b₁ hb₁
  refine ⟨β,β₁,hβ,hβ₁,?_⟩
  intro p h g A hg X
  have he := hg (X.1.map (ZMod.castHom h (ZMod p.val))) (X.2.map (ZMod.castHom h (ZMod p.val)))
  simp only [doublePure_apply, actB, actC,
    pureBlock_reduce h _ _ (d.compatible hn p.property.ne_zero h),
    pureBlock_reduce h _ _ (e.compatible hn p.property.ne_zero h)]
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

end Q484.JointCrystal

