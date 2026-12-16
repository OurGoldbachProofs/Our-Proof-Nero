import Q484.CrystalFull.ManyRatio

namespace Q484.CrystalFull
open Q484.Height Q484.JointCrystal Q484.Stopping Finset
open scoped Classical
attribute [local instance] primeFact
noncomputable section
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  (h : ℕ) (pool : Finset ℕ) [inst : ∀ p : ↥pool, Fact p.val.Prime]
  {G : Type} [Group G] (ρ : ∀ p : ↥pool, G →* PoolEquiv σ h p.val)

theorem pool_quotient (res : (L ≃ₐ[K] L) →* G) (onto : Function.Surjective res)
    (agree : ∀ g p, ρ p (res g) = poolGalois d h pool g p) :
    ∃ f : G →* (poolGalois d h pool).range, Function.Surjective f ∧
      ∀ p g, poolAction d h pool p (f g) = ρ p g := by
  let f : G →* (poolGalois d h pool).range := {
    toFun := fun g => ⟨fun p => ρ p g, by
      obtain ⟨t,rfl⟩ := onto g
      exact ⟨t,funext fun p => (agree t p).symm⟩⟩
    map_one' := Subtype.ext (funext fun p => map_one (ρ p))
    map_mul' := fun x y => Subtype.ext (funext fun p => map_mul (ρ p) x y)
  }
  refine ⟨f,?_,fun _ _ => rfl⟩
  rintro ⟨_,g,rfl⟩
  exact ⟨res g,Subtype.ext (funext (agree g))⟩

set_option maxHeartbeats 1400000 in
theorem pool_ratio [Fintype G] (res : (L ≃ₐ[K] L) →* G) (onto : Function.Surjective res)
    (agree : ∀ g p, ρ p (res g) = poolGalois d h pool g p)
    (W B : ∀ p : ↥pool, Submodule (ZMod p.val) (Words σ h → ZMod p.val))
    (hc : ∀ p, IsCompl (W p) (B p)) (r : ℕ) (z : ∀ p : ↥pool, B p →ₗ[ZMod p.val] W p) :
    letI := poolFintype d h pool
    ((univ.filter fun g => complementEvent W B hc (poolAction d h pool) r g z).card : ℝ) /
        (univ : Finset (poolGalois d h pool).range).card =
      ((univ.filter fun g => complementEvent W B hc ρ r g z).card : ℝ) /
        (univ : Finset G).card := by
  letI := poolFintype d h pool
  obtain ⟨f,surj,hf⟩ := pool_quotient d h pool ρ res onto agree
  have he (g : G) : complementEvent W B hc (poolAction d h pool) r (f g) z =
      complementEvent W B hc ρ r g z := by
    unfold complementEvent
    simp_rw [hf]
  rw [image_event_ratio f surj (fun g => complementEvent W B hc (poolAction d h pool) r g z)]
  simp_rw [he]

end
end Q484.CrystalFull
