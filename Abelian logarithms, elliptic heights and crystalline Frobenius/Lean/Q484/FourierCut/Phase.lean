import Q484.Arch.Shell
import Mathlib

namespace Q484.FourierCut
open Q484.Arch
noncomputable section
variable {d : ℕ}

def realPhase (x : Fin d → ℝ) (u : Fin d → ℤ) : ℂ :=
  UnitAddTorus.mFourier u (fun j => (x j : UnitAddCircle))

theorem realPhase_eq_mFourier (x : Fin d → ℝ) (u : Fin d → ℤ) :
    realPhase x u = UnitAddTorus.mFourier u (fun j => (x j : UnitAddCircle)) := rfl

def phaseZ (v : Fin d → ℝ) (u : Fin d → ℤ) : ℂ :=
  ((2 * Real.pi * ∑ j, (u j : ℝ) * v j : ℝ) : ℂ) * Complex.I

theorem realPhase_eq_exp (x : Fin d → ℝ) (u : Fin d → ℤ) :
    realPhase x u = Complex.exp (phaseZ x u) := by
  change (∏ j, fourier (u j) (x j : UnitAddCircle)) = _
  simp only [fourier_coe_apply, ← Complex.exp_sum, phaseZ]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem norm_realPhase (x : Fin d → ℝ) (u : Fin d → ℤ) :
    ‖realPhase x u‖ = 1 := by
  rw [realPhase_eq_exp, phaseZ, Complex.norm_exp_ofReal_mul_I]

theorem phaseZ_line (x v : Fin d → ℝ) (u : Fin d → ℤ) (t : ℝ) :
    phaseZ (x + t • v) u = phaseZ x u + (t : ℂ) * phaseZ v u := by
  have he : (∑ j, (u j : ℝ) * (x + t • v) j) =
      (∑ j, (u j : ℝ) * x j) + t * ∑ j, (u j : ℝ) * v j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  unfold phaseZ
  rw [he]
  push_cast
  ring

theorem realPhase_hasDerivAt (x v : Fin d → ℝ) (u : Fin d → ℤ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => realPhase (x + s • v) u)
      (realPhase (x + t • v) u * phaseZ v u) t := by
  simp only [realPhase_eq_exp, phaseZ_line]
  have h : HasDerivAt (fun s : ℝ => phaseZ x u + (s : ℂ) * phaseZ v u)
      (phaseZ v u) t := by
    simpa using (((hasDerivAt_id' t).ofReal_comp.mul_const (phaseZ v u)).const_add
      (phaseZ x u))
  exact h.cexp

theorem norm_phaseZ (v : Fin d → ℝ) (u : Fin d → ℤ) :
    ‖phaseZ v u‖ ≤ (2 * Real.pi * ∑ j, |v j|) * (shellRadius u : ℝ) := by
  rw [phaseZ, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_assoc (2 * Real.pi)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [abs_mul, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h : (u j).natAbs ≤ shellRadius u :=
    Finset.le_sup (f := fun i => (u i).natAbs) (Finset.mem_univ j)
  exact_mod_cast (show |u j| ≤ (shellRadius u : ℤ) by
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr h)

end
end Q484.FourierCut
