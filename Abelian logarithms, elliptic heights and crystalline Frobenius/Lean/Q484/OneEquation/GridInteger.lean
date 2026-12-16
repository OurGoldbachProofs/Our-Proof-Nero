import Q484.OneEquation.Comparison
import Q484.CompareFull.Grid

namespace Q484.OneEquation
open Q484.Readout Q484.CompareFull Q484.MovingCompare Q484.Scales
open MvPolynomial
open scoped Classical Matrix
variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [Algebra F ℂ]
  {d k : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem integral_eval (x : ι → ℤ) (f : MvPolynomial ι F) :
    algebraMap F ℂ (eval (fun j => (x j : F)) f) =
      eval₂Hom (algebraMap F ℂ) (fun j => (x j : ℂ)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf => simp only [map_mul,eval_X,eval₂Hom_X',map_intCast,hf]

theorem grid_direction (A : (Fin k → Fin d) → MvPolynomial ι F) (x : ι → ℤ)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    sampleDirection A x (fun _ => Mᵀ) =
      tensorAction k M (fun w => eval₂Hom (algebraMap F ℂ) (fun j => (x j : ℂ)) (A w)) := by
  unfold sampleDirection
  simp only [integral_eval]
  rfl

theorem GridTest.integer {K : Matrix (Fin d) (Fin d) (MvPolynomial ι F)}
    {D : Matrix (Fin d) (Fin d) ℂ} {A : (Fin k → Fin d) → MvPolynomial ι F}
    {m deg B : ℕ} {t : ℝ} {S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))}
    (test : GridTest k K (algebraMap F ℂ) D A m deg B t S)
    (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (x : ι → ℤ) (hx : ∀ j, (x j).natAbs ≤ m ^ B) :
    Close (Q484.Tensor.relabelGroup g S) (deg:ℝ) (1/2)
      ((2:ℝ)^(-(((m:ℝ)*(deg:ℝ)^(2*exponent d k))*smoothR m^t)))
      (sampleDirection A x (fun _ =>
        (D * K.map (eval₂Hom (algebraMap F ℂ) (fun j => (x j : ℂ))))ᵀ)) := by
  rw [grid_direction]
  apply test g
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast hx i

#print axioms grid_direction
#print axioms GridTest.integer
end Q484.OneEquation
