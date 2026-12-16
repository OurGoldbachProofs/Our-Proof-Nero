import Q484.JointCrystal.CurveMixedLocalCharts

open NumberField
namespace Q484.JointCrystal
open Q484.Division

variable {K L G A I J : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
  [IsGalois K L] [AddCommGroup G] [AddCommGroup A]
  [DistribMulAction (L ≃ₐ[K] L) G] [DistribMulAction (L ≃ₐ[K] L) A]

theorem curveMixedLocalCharts_of_frames
    (M : IntermediateField K L) [NumberField M] (w : Ideal (𝓞 M)) (N : ℕ)
    (Q : G) (π : I → G →+ A)
    (comm : ∀ i (g : L ≃ₐ[K] L) x, π i (g • x) = g • π i x)
    (fixed : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
    (T : Subgroup (L ≃ₐ[K] L))
    (ker : M.fixingSubgroup = divStabilizer K L N Q ⊓ T)
    (roots : ∀ g ∈ T, ∀ z : L, z ^ N = 1 → g z = z)
    (f : G → J → M)
    (unit : ∀ x, N • x = N • Q → ∀ j, localPowerUnit w (f x j ^ N))
    (action : ∀ (σ : M ≃ₐ[K] M) x, N • x = N • Q →
      (∀ i, π i (σ.liftNormal L • x) = π i x) →
      ∀ j, f (σ.liftNormal L • x) j = σ (f x j))
    (power : ∀ x y, N • x = N • Q → N • y = N • Q →
      (∀ i, π i x = π i y) → ∀ j, f x j ^ N = f y j ^ N)
    (sep : ∀ x y, N • x = N • Q → N • y = N • Q →
      (∀ i, π i x = π i y) → (∀ j, f x j = f y j) → x = y) :
    curveMixedLocalCharts M w N ((⨅ i, divStabilizer K L N (π i Q)) ⊓ T) := by
  have hf (g : L ≃ₐ[K] L) (x : G) (hx : N • x = N • Q) :
      N • (g • x) = N • Q := by rw [← smul_comm g N,hx,fixed]
  have hp (g : L ≃ₐ[K] L) (hg : g ∈ ⨅ i, divStabilizer K L N (π i Q))
      (x : G) (hx : N • x = N • Q) (i : I) : π i (g • x) = π i x := by
    rw [comm]
    exact divStabilizer_fiber (Subgroup.mem_iInf.mp hg i) (by rw [← map_nsmul,hx,map_nsmul])
  refine ⟨{z | ∃ x, N • x = N • Q ∧ ∃ j, f x j = z},?_,?_,?_⟩
  · rintro _ ⟨x,hx,j,rfl⟩
    exact unit x hx j
  · rintro σ hσ _ ⟨x,hx,j,rfl⟩
    rw [← action σ x hx (hp _ hσ.1 x hx) j]
    exact power _ x (hf _ x hx) hx (hp _ hσ.1 x hx) j
  intro σ hσ hz y
  have he (x : G) (hx : N • x = N • Q) : σ.liftNormal L • x = x := by
    apply sep _ x (hf _ x hx) hx (hp _ hσ.1 x hx)
    intro j
    rw [action σ x hx (hp _ hσ.1 x hx) j]
    exact hz _ ⟨x,hx,j,rfl⟩
  have hm : σ.liftNormal L ∈ M.fixingSubgroup := by
    rw [ker]
    refine ⟨mem_divStabilizer.mpr ⟨?_,he Q rfl,roots _ hσ.2⟩,hσ.2⟩
    intro x hx
    have h := he (x + Q) (by rw [smul_add,hx,zero_add])
    rw [smul_add,he Q rfl] at h
    exact add_right_cancel h
  apply (algebraMap M L).injective
  rw [← AlgEquiv.liftNormal_commutes]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hm _ y.property

end Q484.JointCrystal

