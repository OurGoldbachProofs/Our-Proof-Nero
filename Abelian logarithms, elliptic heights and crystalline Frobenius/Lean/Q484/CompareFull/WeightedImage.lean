import Q484.OneEquation.SampleImage
import Q484.CompareFull.WeightedGrid

namespace Q484.CompareFull
open Q484.OneEquation Q484.Tensor MvPolynomial
open scoped Matrix
variable {ι F K : Type} [Fintype ι] [DecidableEq ι] [Field F] [Algebra F ℂ]
  [Field K] [NumberField K] [Algebra F K] {d k : ℕ}

theorem weightedImage (φ : K →ₐ[ℚ] ℂ)
    (hφ : ∀ x : F, φ (algebraMap F K x) = algebraMap F ℂ x)
    (matrix : Matrix (Fin d) (Fin d) (MvPolynomial ι F))
    (D : Matrix (Fin d) (Fin d) ℂ) (A : (Fin k → Fin d) → MvPolynomial ι F)
    {m B : ℕ} (S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k)))
    (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ) (x : ι → ℤ)
    (hx : ∀ i, (x i).natAbs ≤ m^B) :
    SampleImage k matrix D A m B S (relabelGroup g S)
      (weightedSampleDirection φ A x (fun _ =>
        (D * matrix.map (eval₂Hom (algebraMap F ℂ) (fun j => (x j : ℂ))))ᵀ)) := by
  refine ⟨g,x,rfl,hx,?_⟩
  simp only [weightedSampleDirection, sampleDirection, hφ]

#print axioms weightedImage
end Q484.CompareFull
