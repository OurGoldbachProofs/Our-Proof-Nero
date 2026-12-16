import Q484.CrystalFull.ManyGalois

namespace Q484.CrystalFull
open Q484.Height Q484.JointCrystal
attribute [local instance] primeFact
noncomputable section
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  (h : ℕ) (pool : Finset ℕ) [inst : ∀ p : ↥pool, Fact p.val.Prime]

abbrev PoolEquiv (σ : Type) (h p : ℕ) :=
  (Words σ h → ZMod p) ≃ₗ[ZMod p] (Words σ h → ZMod p)

def poolGalois : (L ≃ₐ[K] L) →* (∀ p : ↥pool, PoolEquiv σ h p.val) where
  toFun g p := leftGalois d ⟨p.val,(inst p).out⟩ h g
  map_one' := funext fun p => map_one (leftGalois d ⟨p.val,(inst p).out⟩ h)
  map_mul' g k := funext fun p => map_mul (leftGalois d ⟨p.val,(inst p).out⟩ h) g k

def poolAction (p : ↥pool) : (poolGalois d h pool).range →* PoolEquiv σ h p.val where
  toFun u := u.val p
  map_one' := rfl
  map_mul' _ _ := rfl

def poolFintype : Fintype (poolGalois d h pool).range := by
  classical
  letI finiteEquiv : ∀ p : ↥pool, Finite (PoolEquiv σ h p.val) := by
    intro p
    exact Finite.of_injective
      (fun e : PoolEquiv σ h p.val => (e : (Words σ h → ZMod p.val) → (Words σ h → ZMod p.val)))
      (fun _ _ he => LinearEquiv.ext (congrFun he))
  exact Fintype.ofFinite _

/-- A single finite quotient and a single lift at all primes in the pool. -/
theorem poolAction_agree (g : L ≃ₐ[K] L) :
    ∃ t : (poolGalois d h pool).range, ∀ p : ↥pool, ∀ y : Words σ h → ZMod p.val,
      leftTate d ⟨p.val,(inst p).out⟩ g y = poolAction d h pool p t y :=
  ⟨⟨poolGalois d h pool g,g,rfl⟩,fun _ _ => rfl⟩

end
end Q484.CrystalFull
