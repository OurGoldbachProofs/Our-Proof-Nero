import Q484.CrystalFull.ManyQuotient
namespace Q484.CrystalFull
open Q484.Height Q484.JointCrystal Q484.General
attribute [local instance] primeFact
noncomputable section
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  (h : ℕ) (pool : Finset ℕ) [inst : ∀ p : ↥pool, Fact p.val.Prime]

theorem descend_finite_action {G H T : Type} [Group G] [Group H] [Group T]
    (f : G →* H) (onto : Function.Surjective f) (a : G →* T)
    (trivial : ∀ g, f g = 1 → a g = 1) :
    ∃ ρ : H →* T, ∀ g, ρ (f g) = a g := by
  choose s hs using onto
  have agree (x y : G) (he : f x = f y) : a x = a y := by
    have ht := trivial (x*y⁻¹) (by rw [map_mul, map_inv, he, mul_inv_cancel])
    rwa [map_mul,map_inv,mul_inv_eq_one] at ht
  refine ⟨{toFun := fun t => a (s t)
           map_one' := trivial _ (hs 1)
           map_mul' := fun x y => ?_},fun g => agree _ _ (hs _)⟩
  rw [← map_mul]
  exact agree _ _ (by rw [hs,map_mul,hs,hs])

theorem restriction_descent [Normal K L] (M : Type) [Field M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] [Normal K M]
    (fixed : ∀ g : L ≃ₐ[K] L, g.restrictNormal M = 1 →
      ∀ p : ↥pool, ∀ i, reducedPair d ⟨p.val,(inst p).out⟩ i g = 1) :
    ∃ ρ : ∀ p : ↥pool, (M ≃ₐ[K] M) →* PoolEquiv σ h p.val,
      ∃ res : (L ≃ₐ[K] L) →* (M ≃ₐ[K] M), Function.Surjective res ∧
        ∀ g p, ρ p (res g) = poolGalois d h pool g p := by
  let res : (L ≃ₐ[K] L) →* (M ≃ₐ[K] M) := AlgEquiv.restrictNormalHom M
  have onto : Function.Surjective res := AlgEquiv.restrictNormalHom_surjective L
  obtain ⟨a,ha⟩ := descend_finite_action res onto (poolGalois d h pool) (by
    intro g hg
    funext p
    apply LinearEquiv.ext
    intro x
    change (tensorMatrix (2*h) (leftFamily
      (fun i => (reducedPair d ⟨p.val,(inst p).out⟩ i g).val))).mulVec x = x
    simp only [fixed g hg p, Units.val_one, leftFamily_one, tensorMatrix_one, Matrix.one_mulVec])
  refine ⟨fun p => {toFun := fun t => a t p
                    map_one' := congrFun (map_one a) p
                    map_mul' := fun x y => congrFun (map_mul a x y) p},
    res,onto,fun g p => congrFun (ha g) p⟩

end
end Q484.CrystalFull
