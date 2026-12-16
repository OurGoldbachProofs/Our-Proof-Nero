import Q484.FourierCut.GridLift
import Q484.Tubes.RealDirection
import Q484.Readout.Basis

namespace Q484.FourierCut
open Q484.Readout Q484.Tubes
noncomputable section

def torsionEquiv (n N : ℕ) [NeZero N] : (Fin n → ZMod N) ≃ (Fin n → Fin N) where
  toFun x i := ⟨(x i).val, ZMod.val_lt _⟩
  invFun y i := ((y i).val : ZMod N)
  left_inv x := funext fun i => ZMod.natCast_zmod_val (x i)
  right_inv y := by
    funext i
    apply Fin.ext
    exact (ZMod.val_natCast N (y i).val).trans (Nat.mod_eq_of_lt (y i).isLt)

variable {n N : ℕ} [NeZero N] {V G : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup G] (e : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ))
    (u : V) (exp : V →+ G)

theorem complexify_grid_torsion (x : Fin n → ZMod N) :
    complexify (gridPoint (torsionEquiv n N x)) =
      periodFraction N (fun i => ((x i).val : ℤ)) := by
  funext i
  change (((x i).val / (N : ℝ) : ℝ) : ℂ) = (((x i).val : ℤ) : ℂ) / N
  push_cast
  rfl

def familyLift : (ℂ × (Fin n → ℂ)) →L[ℂ] (Fin n → ℂ) :=
  (ContinuousLinearMap.fst ℂ ℂ (Fin n → ℂ)).smulRight (t u) +
    (e.trans t).toLinearMap.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℂ ℂ _)

theorem familyLift_apply (z : ℂ × (Fin n → ℂ)) :
    familyLift e t u z = z.1 • t u + t (e z.2) := rfl

theorem familyLift_period (r : ℂ) (x : Fin n → ZMod N) :
    exp (t.symm (familyLift e t u (r, complexify (gridPoint (torsionEquiv n N x))))) =
      exp (r • u) + periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N x := by
  rw [familyLift_apply, complexify_grid_torsion]
  simp only [map_add, map_smul, LinearEquiv.symm_apply_apply]
  rfl

theorem familyLift_real (r : ℝ) (x : Fin n → ZMod N) :
    exp (t.symm (familyLift e t u ((r : ℂ), complexify (gridPoint (torsionEquiv n N x))))) =
      exp ((r : ℂ) • u) + periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N x :=
  familyLift_period e t u exp r x

theorem familyLift_grid (a : Fin N) (x : Fin n → ZMod N) :
    exp (t.symm (familyLift e t u ((a.val : ℂ) / N, complexify (gridPoint (torsionEquiv n N x))))) =
      exp (((a.val : ℂ) / N) • u) + periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N x :=
  familyLift_period e t u exp _ x

end
end Q484.FourierCut
