import Q484.Height.WordReduction
import Q484.Stopping.TargetReindex

namespace Q484.JointCrystal
open Q484.Height Q484.Readout Q484.Stopping Q484.Upper Q484.Crystal Matrix
noncomputable section

variable {N d : ℕ} (k : ℕ) (M : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)

def curveBoxLinear : CoordinateAut (Fin d) N where
  toLinearMap := M.val.mulVecLin
  invFun := M.inv.mulVec
  left_inv z := by
    change M.inv *ᵥ (M.val *ᵥ z) = z
    rw [mulVec_mulVec,M.inv_val,one_mulVec]
  right_inv z := by
    change M.val *ᵥ (M.inv *ᵥ z) = z
    rw [mulVec_mulVec,M.val_inv,one_mulVec]

def curveBoxAction : CoordinateAut (Fin k → Fin d) N :=
  orderedTensor (ZMod N) (Fin d) k (curveBoxLinear M)

theorem curveBoxAction_apply (x : (Fin k → Fin d) → ZMod N) :
    curveBoxAction k M x =
      (Matrix.of fun i j : Fin k → Fin d => ∏ t, M.val (i t) (j t)).mulVec x := by
  have h : LinearMap.toMatrix' (curveBoxLinear M).toLinearMap = M.val := by
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrix'_apply]
    change (M.val *ᵥ Pi.single j 1) i = _
    simp [Matrix.mulVec_single]
  rw [curveBoxAction,orderedTensor_apply,h]

variable {I J Γ : Type} [Group Γ] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (ρ : Γ →* CoordinateAut (Col I J) N) (g : Γ)

private theorem curveBoxMul (a b : CoordinateAut (Col I J) N) (h : a*b = 1) :
    (LinearMap.toMatrix' a.toLinearMap).submatrix e e *
      (LinearMap.toMatrix' b.toLinearMap).submatrix e e = 1 := by
  have he : a.toLinearMap.comp b.toLinearMap = LinearMap.id := by
    exact congrArg (fun c : CoordinateAut (Col I J) N => c.toLinearMap) h
  ext i j
  rw [Matrix.mul_apply]
  refine (Equiv.sum_comp e (fun l => LinearMap.toMatrix' a.toLinearMap (e i) l *
    LinearMap.toMatrix' b.toLinearMap l (e j))).trans ?_
  rw [← Matrix.mul_apply,← LinearMap.toMatrix'_comp,he,LinearMap.toMatrix'_id]
  simp [Matrix.one_apply]

def curveBoxMatrix : (Matrix (Fin d) (Fin d) (ZMod N))ˣ where
  val := (LinearMap.toMatrix' (ρ g).toLinearMap).submatrix e e
  inv := (LinearMap.toMatrix' ((ρ g)⁻¹).toLinearMap).submatrix e e
  val_inv := curveBoxMul e _ _ (mul_inv_cancel (ρ g))
  inv_val := curveBoxMul e _ _ (inv_mul_cancel (ρ g))

theorem curveBoxWord (x : MarkWord I J k → ZMod N) :
    targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin k)) e) (wordRepresentation k ρ g x) =
      curveBoxAction k (curveBoxMatrix e ρ g)
        (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin k)) e) x) := by
  rw [wordRepresentation_apply,curveBoxAction_apply]
  funext i
  exact (Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin k)) e)
    (fun j : MarkWord I J k =>
      (∏ t, LinearMap.toMatrix' (ρ g).toLinearMap (e (i t)) (j t)) * x j)).symm

theorem curveBoxWordMap (S : AddSubgroup (MarkWord I J k → ZMod N)) :
    (S.map (wordRepresentation k ρ g).toAddEquiv.toAddMonoidHom).map
        (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin k)) e)).toAddMonoidHom =
      (S.map (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin k)) e)).toAddMonoidHom).map
        (curveBoxAction k (curveBoxMatrix e ρ g)).toAddEquiv.toAddMonoidHom := by
  rw [AddSubgroup.map_map,AddSubgroup.map_map]
  apply congrArg (fun h => S.map h)
  apply AddMonoidHom.ext
  exact curveBoxWord k e ρ g

end
end Q484.JointCrystal
