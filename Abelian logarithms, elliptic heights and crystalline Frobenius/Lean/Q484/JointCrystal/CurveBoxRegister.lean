import Q484.JointCrystal.CurveBoxTransport
import Q484.General.CorrectionTransfer

namespace Q484.JointCrystal
open Q484.Crystal Q484.Upper Q484.Local
noncomputable section

variable {I J I₀ : Type} {N d : ℕ} (Drow : Type)
    (e : I₀ ≃ (Col I J → ZMod N)) (u v : CoordinateAut (Col I J) N)

def curveBoxRegister : Equiv.Perm (I₀ × Drow) :=
  Equiv.prodCongr ((e.trans u.toEquiv).trans e.symm) (Equiv.refl Drow)

theorem curveBoxRegister_apply (x : I₀ × Drow) :
    curveBoxRegister Drow e u x = (e.symm (u (e x.1)), x.2) := rfl

theorem curveBoxRegister_one :
    curveBoxRegister Drow e 1 = 1 := by
  apply Equiv.ext
  intro x
  change (e.symm (e x.1), x.2) = x
  rw [e.symm_apply_apply]

theorem curveBoxRegister_mul :
    curveBoxRegister Drow e (u * v) = curveBoxRegister Drow e u * curveBoxRegister Drow e v := by
  apply Equiv.ext
  intro x
  change (e.symm (u (v (e x.1))), x.2) = (e.symm (u (e (e.symm (v (e x.1))))), x.2)
  rw [e.apply_symm_apply]

def curveBoxRegisterHom : CoordinateAut (Col I J) N →* Equiv.Perm (I₀ × Drow) where
  toFun := curveBoxRegister Drow e
  map_one' := curveBoxRegister_one Drow e
  map_mul' := curveBoxRegister_mul Drow e

theorem curveBoxRegister_inv :
    curveBoxRegister Drow e (u⁻¹) = (curveBoxRegister Drow e u)⁻¹ :=
  map_inv (curveBoxRegisterHom Drow e) u

theorem curveBoxRegister_fiber (x y : I₀ × Drow) :
    (curveBoxRegister Drow e u x).1 = (curveBoxRegister Drow e u y).1 ↔ x.1 = y.1 := by
  exact (e.symm.injective.comp (u.injective.comp e.injective)).eq_iff

theorem curveBoxRegister_shear_comp {R : Type} (A : Matrix (I₀ × Drow) (I₀ × Drow) R) :
    waveShear (curveBoxRegister Drow e v) (waveShear (curveBoxRegister Drow e u) A) =
      waveShear (curveBoxRegister Drow e (u * v)) A := by
  rw [curveBoxRegister_mul]
  rfl

variable {F : Type} [Field F] [Fintype I₀] [Fintype Drow]

theorem curveBoxRegister_rank (A : Matrix (I₀ × Drow) (I₀ × Drow) F) :
    (A.submatrix (curveBoxRegister Drow e u) (curveBoxRegister Drow e v)).rank = A.rank := by
  rw [Matrix.rank_submatrix]

theorem curveBoxRegister_shear_rank [DecidableEq I₀] [DecidableEq Drow]
    (A : Matrix (I₀ × Drow) (I₀ × Drow) F) :
    (1 - waveShear (curveBoxRegister Drow e u) A).rank = (1 - A).rank := by
  let π := curveBoxRegister Drow e u
  have he : 1 - waveShear π A = (1 - A).submatrix π π := by
    ext i j
    simp only [waveShear, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.one_apply,
      Equiv.apply_eq_iff_eq]
  rw [he, Matrix.rank_submatrix]

def curveBoxGridEquiv (h : Fin d ≃ Col I J) (N : ℕ) :
    (Fin d → ZMod N) ≃ (Col I J → ZMod N) :=
  Equiv.arrowCongr h (Equiv.refl (ZMod N))

theorem curveBoxRegister_transport [Fintype (Col I J)] [DecidableEq (Col I J)]
    {Γ : Type} [Group Γ] (h : Fin d ≃ Col I J)
    (ρ : Γ →* CoordinateAut (Col I J) N) (g : Γ) (x : Fin d → ZMod N) (r : Drow) :
    curveBoxRegister Drow (curveBoxGridEquiv h N) (ρ g) (x,r) =
      (curveBoxTransport (curveBoxMatrix h ρ g).val (curveBoxMatrix h ρ g).isUnit x,r) := by
  change ((ρ g (x ∘ h.symm)) ∘ h,r) = _
  have he := curveBoxTransport_col h ρ g (x ∘ h.symm)
  have hx : (x ∘ h.symm) ∘ h = x := funext fun i => congrArg x (h.symm_apply_apply i)
  rw [hx] at he
  rw [he]

end
end Q484.JointCrystal


