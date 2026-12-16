import Q484.OneEquation.GridInteger
import Q484.OneEquation.GaloisWitness
namespace Q484.OneEquation
open Q484.Readout Q484.CompareFull Q484.MovingCompare Q484.Scales
open MvPolynomial
open scoped Classical Matrix
variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [Algebra F ℂ]
  {d k : ℕ}


def SampleImage (k : ℕ) (K : Matrix (Fin d) (Fin d) (MvPolynomial ι F))
    (D : Matrix (Fin d) (Fin d) ℂ) (A : (Fin k → Fin d) → MvPolynomial ι F)
    (m B : ℕ) (S S' : AddSubgroup ((Fin k → Fin d) → ZMod (m^k)))
    (y : (Fin k → Fin d) → ℂ) : Prop :=
  ∃ (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ) (x : ι → ℤ),
    S' = Q484.Tensor.relabelGroup g S ∧ (∀ i, (x i).natAbs ≤ m ^ B) ∧
    y = sampleDirection A x (fun _ =>
      (D * K.map (eval₂Hom (algebraMap F ℂ) (fun j => (x j : ℂ))))ᵀ)

theorem sampleImage_close {K : Matrix (Fin d) (Fin d) (MvPolynomial ι F)}
    {D : Matrix (Fin d) (Fin d) ℂ} {A : (Fin k → Fin d) → MvPolynomial ι F}
    {m deg B : ℕ} {t : ℝ} {S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))}
    (test : GridTest k K (algebraMap F ℂ) D A m deg B t S) :
    ∀ S' y, SampleImage k K D A m B S S' y →
      Close S' (deg:ℝ) (1/2)
        ((2:ℝ)^(-(((m:ℝ)*(deg:ℝ)^(2*exponent d k))*smoothR m^t))) y := by
  rintro _ _ ⟨g,x,rfl,hx,rfl⟩
  exact test.integer g x hx

#print axioms sampleImage_close
end Q484.OneEquation
