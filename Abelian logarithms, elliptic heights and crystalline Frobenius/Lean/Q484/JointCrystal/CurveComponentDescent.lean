import Q484.Division.Fiber
namespace Q484.JointCrystal
open Q484.Division

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]
  {G Y B : Type} [AddCommGroup G] [DistribMulAction (L ≃ₐ[K] L) G]
  [MulAction (L ≃ₐ[K] L) Y]

theorem curve_component_descent
    (M : IntermediateField K L) [Normal K M]
    (N : ℕ) (Q : G) (sub : M.fixingSubgroup ≤ divStabilizer K L N Q)
    (c : G → Y) (hc : ∀ (g : L ≃ₐ[K] L) x, c (g • x) = g • c x)
    (π : Y → B) (read : Y → L)
    (eqv : ∀ (g : L ≃ₐ[K] L) y, π (g • y) = π y → read (g • y) = g (read y)) :
    ∃ f : Y → M, (∀ y, read y ∈ M → algebraMap M L (f y) = read y) ∧
      ∀ x, N • x = N • Q → algebraMap M L (f (c x)) = read (c x) ∧
        ∀ σ : M ≃ₐ[K] M, π (σ.liftNormal L • c x) = π (c x) →
          f (σ.liftNormal L • c x) = σ (f (c x)) := by
  classical
  let f : Y → M := fun y => if h : read y ∈ M then ⟨read y,h⟩ else 0
  have val (y : Y) (h : read y ∈ M) : algebraMap M L (f y) = read y := by
    simpa only [f,dif_pos h] using (show algebraMap M L (⟨read y,h⟩ : M) = read y from rfl)
  refine ⟨f,val,?_⟩
  intro x hx
  have mem : read (c x) ∈ M := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup M, IntermediateField.mem_fixedField_iff]
    intro g hg
    have h : g • c x = c x := (hc g x).symm.trans (congrArg c (divStabilizer_fiber (sub hg) hx))
    exact (eqv g (c x) (congrArg π h)).symm.trans (congrArg read h)
  refine ⟨val _ mem,?_⟩
  intro σ hp
  have e : read (σ.liftNormal L • c x) = algebraMap M L (σ (f (c x))) := by
    rw [eqv _ _ hp, ← val _ mem, AlgEquiv.liftNormal_commutes]
  apply (algebraMap M L).injective
  refine (val _ ?_).trans e
  rw [e]
  exact (σ (f (c x))).property

end Q484.JointCrystal

