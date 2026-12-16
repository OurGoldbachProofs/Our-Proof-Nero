import Mathlib

namespace Q484.Crystal
noncomputable section

variable {K A B C D E F : Type*} [CommRing K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
  [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]

/-- Boundaries as a subspace of cycles in the three relevant Čech degrees. -/
def cechBoundaries (d : A →ₗ[K] B) (δ : B →ₗ[K] C)
    (hd : ∀ x, δ (d x) = 0) : Submodule K (LinearMap.ker δ) :=
  LinearMap.range (d.codRestrict (LinearMap.ker δ) hd)

variable (d : A →ₗ[K] B) (δ : B →ₗ[K] C) (e : D →ₗ[K] E) (ε : E →ₗ[K] F)
  (hd : ∀ x, δ (d x) = 0) (he : ∀ x, ε (e x) = 0)
  (u : A ≃ₗ[K] D) (v : B ≃ₗ[K] E) (w : C ≃ₗ[K] F)
  (h₀ : ∀ x, v (d x) = e (u x)) (h₁ : ∀ y, w (δ y) = ε (v y))

def cechCycleEquiv (δ : B →ₗ[K] C) (ε : E →ₗ[K] F)
    (v : B ≃ₗ[K] E) (w : C ≃ₗ[K] F)
    (h₁ : ∀ y, w (δ y) = ε (v y)) :
    LinearMap.ker δ ≃ₗ[K] LinearMap.ker ε where
  toFun y := ⟨v y, by
    change ε (v y) = 0
    rw [← h₁, LinearMap.mem_ker.mp y.property, map_zero]⟩
  invFun y := ⟨v.symm y, by
    change δ (v.symm y) = 0
    apply w.injective
    rw [h₁, v.apply_symm_apply, LinearMap.mem_ker.mp y.property, map_zero]⟩
  left_inv y := Subtype.ext (v.symm_apply_apply y)
  right_inv y := Subtype.ext (v.apply_symm_apply y)
  map_add' x y := Subtype.ext (map_add v (x : B) (y : B))
  map_smul' a x := Subtype.ext (map_smul v a (x : B))

include h₀ in
theorem cechBoundaryMap :
    (cechBoundaries d δ hd).map (cechCycleEquiv δ ε v w h₁).toLinearMap =
      cechBoundaries e ε he := by
  ext y
  constructor
  · rintro ⟨x, ⟨a, rfl⟩, rfl⟩
    exact ⟨u a, Subtype.ext (h₀ a).symm⟩
  · rintro ⟨b, rfl⟩
    refine ⟨_, ⟨u.symm b, rfl⟩, Subtype.ext ?_⟩
    change v (d (u.symm b)) = e b
    rw [h₀, u.apply_symm_apply]

/-- A degreewise comparison commuting with both differentials induces
an equivalence of first cohomology, with no dimension assumption. -/
def cechH1Equiv (h₀ : ∀ x, v (d x) = e (u x)) (h₁ : ∀ y, w (δ y) = ε (v y)) :
    (LinearMap.ker δ ⧸ cechBoundaries d δ hd) ≃ₗ[K]
      (LinearMap.ker ε ⧸ cechBoundaries e ε he) :=
  Submodule.Quotient.equiv _ _ (cechCycleEquiv δ ε v w h₁)
    (cechBoundaryMap d δ e ε hd he u v w h₀ h₁)

end
end Q484.Crystal
