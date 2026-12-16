import Q484.Readout.GaloisOrdered
import Q484.General.Tensor

namespace Q484.Mixed
open Q484.Readout Q484.Main Q484.General
noncomputable section
variable {I G : Type} [Group G] {d ℓ : ℕ} [Fact ℓ.Prime]
    (e : Fin d ≃ Letter I) (k : ℕ)

def rhoWord : (Fin k → Fin d) ≃ (Fin k → Letter I) where
  toFun w := e ∘ w
  invFun y := e.symm ∘ y
  left_inv w := by funext i; simp
  right_inv y := by funext i; simp

def rhoCoordinates : ((Fin k → Fin d) → ZMod ℓ) ≃ₗ[ZMod ℓ] ((Fin k → Letter I) → ZMod ℓ) where
  toFun v y := v ((rhoWord e k).symm y)
  invFun v w := v (rhoWord e k w)
  left_inv v := by funext w; simp
  right_inv v := by funext y; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (ρ : G →* (((Fin k → Letter I) → ZMod ℓ) ≃ₗ[ZMod ℓ] ((Fin k → Letter I) → ZMod ℓ)))

def rhoFin : G →* (((Fin k → Fin d) → ZMod ℓ) ≃ₗ[ZMod ℓ] ((Fin k → Fin d) → ZMod ℓ)) where
  toFun g := ((rhoCoordinates e k).trans (ρ g)).trans (rhoCoordinates e k).symm
  map_one' := by
    ext v w
    simp
  map_mul' g h := by
    ext v w
    simp

theorem rhoFin_apply (g : G) (v : (Fin k → Fin d) → ZMod ℓ) (w : Fin k → Fin d) :
    rhoFin e k ρ g v w = ρ g (fun y => v (e.symm ∘ y)) (e ∘ w) := rfl

variable [Fintype I] [DecidableEq I]

theorem rhoFin_shear (g : G) (b : I → ℤ)
    (h : ∀ z, ρ g z = ((intTensorShear k b).map (Int.castRingHom (ZMod ℓ))).mulVec z)
    (v : (Fin k → Fin d) → ZMod ℓ) :
    rhoFin e k ρ g v = (tensorMatrix k ((LinearMap.toMatrix'
      (coordinateShear (fun i => (b i : ZMod ℓ))).toLinearMap).submatrix e e)).mulVec v := by
  funext w
  rw [rhoFin_apply, h, cast_tensor_matrix]
  symm
  unfold Matrix.mulVec dotProduct
  apply Fintype.sum_equiv (rhoWord e k)
  intro y
  have hy : e.symm ∘ (rhoWord e k y) = y := (rhoWord e k).symm_apply_apply y
  exact congrArg₂ (fun a b : ZMod ℓ => a * b) rfl (congrArg v hy.symm)

end
end Q484.Mixed
