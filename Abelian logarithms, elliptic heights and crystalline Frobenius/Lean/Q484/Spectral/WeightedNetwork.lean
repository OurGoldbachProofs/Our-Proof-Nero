import Q484.Spectral.ChainNetwork

namespace Q484.Spectral
open Polynomial
open scoped Classical

variable {s d : ℕ} {C H : Type} [Fintype C] [Fintype H] [DecidableEq C] [DecidableEq H]

/-- The sample scalar is outside the tensor power, including the excess
Laurent shift needed to give all samples the same denominator. -/
theorem weightedNetwork (t : ℕ) (q : GaussianInt[X])
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) GaussianInt[X])
    (L : Matrix (EndIndex s d) (C × H) GaussianInt[X])
    (R : Matrix (C × H) (EndIndex s d) GaussianInt[X])
    (N l m r : ℕ) (z : ℂ) (hz : z ≠ 0) (b : Bool) :
    let f := if b then gaussianPlus else gaussianMinus
    let U := fun w i => (M w i).map (gaussianEval f m z)
    let P := R.map (gaussianEval f r z)
    let Q := L.map (gaussianEval f l z)
    signedEvaluation (t := t) (weightedChain q M L R) N z b =
        (gaussianEval f N z q * z ^ (t*(l+s*m+r))) • chainOutput U P Q ∧
    ∃ B : ∀ i, Matrix (extendedBasis s d t i)
        (Fin t × (Fin s ⊕ Bool) → transferInput s d C H i) ℂ,
      extendTensor (chainOutput U P Q) = contractSites B
        (siteProduct (d := fun _ => transferInput s d C H)
          (fun j : Fin t × (Fin s ⊕ Bool) => chainFactor U P Q j.2)) := by
  intro f U P Q
  exact ⟨weightedChain_eval (t := t) q M L R N l m r z hz b, chainNetwork t U P Q⟩

end Q484.Spectral
