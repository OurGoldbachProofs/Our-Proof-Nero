import Q484.OneEquation.GridInteger

namespace Q484.Mixed
open Q484.OneEquation Q484.CompareFull Q484.MovingCompare Q484.Scales
open MvPolynomial
open scoped Classical Matrix

variable (B : Type) [Field B] [NumberField B] [Algebra B ℂ]
  {ι : Type} {d k : ℕ}

theorem eval₂_lift_rat (x : ι → ℂ) (f : MvPolynomial ι ℚ) :
    eval₂Hom (algebraMap B ℂ) x (MvPolynomial.map (algebraMap ℚ B) f) =
      eval₂Hom (algebraMap ℚ ℂ) x f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf => simp only [map_mul, MvPolynomial.map_X, eval₂Hom_X', hf]

variable [Fintype ι] [DecidableEq ι]

theorem sampleDirection_lift (A : (Fin k → Fin d) → MvPolynomial ι ℚ)
    (x : ι → ℤ) (U : Fin k → Matrix (Fin d) (Fin d) ℂ) :
    sampleDirection (fun w => MvPolynomial.map (algebraMap ℚ B) (A w)) x U =
      sampleDirection A x U := by
  unfold sampleDirection
  simp only [integral_eval, eval₂_lift_rat]

theorem grid_integer_lift {K : Matrix (Fin d) (Fin d) (MvPolynomial ι ℚ)}
    {D : Matrix (Fin d) (Fin d) ℂ} {A : (Fin k → Fin d) → MvPolynomial ι ℚ}
    {m deg b : ℕ} {t : ℝ} {S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))}
    (test : GridTest k K (algebraMap ℚ ℂ) D A m deg b t S)
    (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (x : ι → ℤ) (hx : ∀ j, (x j).natAbs ≤ m ^ b) :
    Close (Q484.Tensor.relabelGroup g S) (deg:ℝ) (1/2)
      ((2:ℝ)^(-(((m:ℝ)*(deg:ℝ)^(2*exponent d k))*smoothR m^t)))
      (sampleDirection (fun w => MvPolynomial.map (algebraMap ℚ B) (A w)) x (fun _ =>
        (D * K.map (eval₂Hom (algebraMap ℚ ℂ) (fun j => (x j : ℂ))))ᵀ)) := by
  rw [sampleDirection_lift]
  exact test.integer g x hx

end Q484.Mixed
