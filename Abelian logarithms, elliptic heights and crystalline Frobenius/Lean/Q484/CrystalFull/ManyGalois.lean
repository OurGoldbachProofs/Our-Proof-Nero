import Q484.CrystalFull.ManyLeftStable
import Q484.General.Tensor

namespace Q484.CrystalFull
open Q484.Height Q484.JointCrystal Q484.General
attribute [local instance] primeFact
noncomputable section
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {R : Type} [CommRing R]

theorem leftFamily_one : leftFamily (fun _ : Option σ => (1 : Frame R)) = 1 := by
  ext i j
  rcases i with ⟨s,a,b⟩
  rcases j with ⟨t,c,d⟩
  by_cases h : s = t <;> by_cases k : b = d <;> simp [leftFamily,Matrix.one_apply,h,k]

theorem leftFamily_mul (U V : Option σ → Frame R) :
    leftFamily (fun t => U t * V t) = leftFamily U * leftFamily V := by
  ext i j
  have he (l : Letter σ) : leftFamily U i l =
      ∑ k : Fin 2, if l = (i.1,k,i.2.2) then U i.1 i.2.1 k else 0 := by
    rcases l with ⟨r,u,v⟩
    by_cases hr : i.1 = r
    · subst r
      by_cases hv : i.2.2 = v
      · subst v
        simp [leftFamily]
      · simp [leftFamily,hv,Ne.symm hv]
    · simp [leftFamily,hr,Ne.symm hr]
  rw [Matrix.mul_apply]
  simp only [he,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  by_cases h : i.1 = j.1 ∧ i.2.2 = j.2.2
  · simp only [leftFamily,Matrix.of_apply,if_pos h,Matrix.mul_apply]
  · simp [leftFamily,h]

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)

def leftMatrix (p : Nat.Primes) (h : ℕ) :
    (L ≃ₐ[K] L) →* Matrix (Words σ h) (Words σ h) (ZMod p.val) where
  toFun g := tensorMatrix (2*h) (leftFamily (fun b => (reducedPair d p b g).val))
  map_one' := by
    simp only [map_one,Units.val_one,leftFamily_one,tensorMatrix_one]
  map_mul' g k := by
    simp only [map_mul,Units.val_mul,leftFamily_mul,tensorMatrix_mul]

def leftGalois (p : Nat.Primes) (h : ℕ) : (L ≃ₐ[K] L) →*
    ((Words σ h → ZMod p.val) ≃ₗ[ZMod p.val] (Words σ h → ZMod p.val)) where
  toFun g := {
    toLinearMap := (leftMatrix d p h g).mulVecLin
    invFun := (leftMatrix d p h g⁻¹).mulVec
    left_inv := by
      intro x
      change (leftMatrix d p h g⁻¹).mulVec ((leftMatrix d p h g).mulVec x) = x
      rw [Matrix.mulVec_mulVec,← map_mul,inv_mul_cancel,map_one,Matrix.one_mulVec]
    right_inv := by
      intro x
      change (leftMatrix d p h g).mulVec ((leftMatrix d p h g⁻¹).mulVec x) = x
      rw [Matrix.mulVec_mulVec,← map_mul,mul_inv_cancel,map_one,Matrix.one_mulVec] }
  map_one' := by
    apply LinearEquiv.ext
    intro x
    change (leftMatrix d p h 1).mulVec x = x
    rw [map_one,Matrix.one_mulVec]
  map_mul' g k := by
    apply LinearEquiv.ext
    intro x
    change (leftMatrix d p h (g*k)).mulVec x =
      (leftMatrix d p h g).mulVec ((leftMatrix d p h k).mulVec x)
    rw [Matrix.mulVec_mulVec,map_mul]

theorem leftGalois_apply (p : Nat.Primes) (h : ℕ) (g : L ≃ₐ[K] L)
    (x : Words σ h → ZMod p.val) : leftGalois d p h g x = leftTate d p g x := rfl

end
end Q484.CrystalFull
