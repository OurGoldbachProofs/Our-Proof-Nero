import Q484.Smooth.GlobalRegister
import Q484.Smooth.GlobalBlocks
import Q484.Smooth.PassiveTransport
import Q484.Smooth.SpectatorLift

namespace Q484.Smooth
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 2000000
variable {A L Q Λ X F W I P Y : Type} {H : ℕ}
  (labels : Λ ≃ L × Q) (orb : A × L ≃ P × Y) (reg : W × I ≃ F)
  (row : (Q × X) × P ≃ Fin H) (idx : I × ((Q × W) × P) ≃ Fin H)

def globalPassiveRow : Λ × (A × X) ≃ Fin H × Y where
  toFun x := (row (((labels x.1).2,x.2.2),(orb (x.2.1,(labels x.1).1)).1),
    (orb (x.2.1,(labels x.1).1)).2)
  invFun y := (labels.symm ((orb.symm ((row.symm y.1).2,y.2)).2,(row.symm y.1).1.1),
    (orb.symm ((row.symm y.1).2,y.2)).1,(row.symm y.1).1.2)
  left_inv x := by simp
  right_inv y := by simp

def globalPassiveCol (A : Type) : (((A × L) × (Q × W)) × I) ≃ A × (Λ × F) where
  toFun x := (x.1.1.1,labels.symm (x.1.1.2,x.1.2.1),reg (x.1.2.2,x.2))
  invFun y := (((y.1,(labels y.2.1).1),((labels y.2.1).2,(reg.symm y.2.2).1)),(reg.symm y.2.2).2)
  left_inv x := by simp
  right_inv y := by simp

variable [DecidableEq Q] [DecidableEq P] [DecidableEq A] [DecidableEq Λ] [DecidableEq Y]

def globalPassiveCore (M : Matrix X F ℂ) : Matrix (Fin H) (Fin H) ℂ :=
  Matrix.of fun i j =>
    if (row.symm i).1.1 = (idx.symm j).2.1.1 ∧ (row.symm i).2 = (idx.symm j).2.2 then
      M (row.symm i).1.2 (reg ((idx.symm j).2.1.2,(idx.symm j).1)) else 0

theorem globalPassiveTransport (M : Matrix X F ℂ) :
    (globalBlocksC Λ ((1 : Matrix A A ℂ) ⊗ₖ M)).submatrix id (globalPassiveCol labels reg A) =
      passiveTransport (globalPassiveRow labels orb row)
        (passiveEquiv (spectatorEquiv orb (Q × W)) idx) (globalPassiveCore reg row idx M) := by
  ext ⟨l,a,x⟩ ⟨⟨⟨b,t⟩,q,w⟩,i⟩ : 1
  have he : l = labels.symm (t,q) ∧ a = b ↔
      ((labels l).2 = q ∧ (orb (a,(labels l).1)).1 = (orb (b,t)).1) ∧
        (orb (a,(labels l).1)).2 = (orb (b,t)).2 := by
    constructor
    · rintro ⟨rfl,rfl⟩
      simp
    · rintro ⟨⟨hq,hp⟩,hy⟩
      have h := orb.injective (Prod.ext hp hy)
      exact ⟨labels.injective (by rw [labels.apply_symm_apply]; exact Prod.ext (congrArg Prod.snd h) hq),
        congrArg Prod.fst h⟩
  simp only [globalBlocksC,globalBlocksIndex,globalPassiveCol,Matrix.submatrix_apply,
    Matrix.blockDiagonal_apply,Prod.swap,Equiv.coe_fn_mk,id_eq,Matrix.kronecker_apply,
    Matrix.one_apply,passiveTransport,globalPassiveRow,passiveEquiv,spectatorEquiv,
    globalPassiveCore,Matrix.of_apply,Equiv.symm_apply_apply]
  split_ifs <;> simp only [one_mul,zero_mul,mul_one,mul_zero] <;> first | rfl | exfalso; tauto

theorem globalPassiveTransportD (M : Matrix F X ℂ) :
    (globalBlocksD Λ ((1 : Matrix A A ℂ) ⊗ₖ M)).submatrix (globalPassiveCol labels reg A) id =
      passiveTransport (passiveEquiv (spectatorEquiv orb (Q × W)) idx)
        (globalPassiveRow labels orb row) (globalPassiveCore reg row idx M.transpose).transpose := by
  ext i j : 1
  have h := congrArg (fun B : Matrix _ _ ℂ => B j i)
    (globalPassiveTransport labels orb reg row idx M.transpose)
  have kron {B C R S : Type} (T : Matrix B C ℂ) (V : Matrix R S ℂ)
      (x : B × R) (y : C × S) : (T ⊗ₖ V) x y = T x.1 y.1 * V x.2 y.2 := rfl
  simp only [globalBlocksD,globalBlocksC,Matrix.submatrix_apply,Matrix.blockDiagonal_apply,
    kron,Matrix.transpose_apply,passiveTransport,Matrix.one_apply] at h ⊢
  simpa only [eq_comm] using h

end
end Q484.Smooth



