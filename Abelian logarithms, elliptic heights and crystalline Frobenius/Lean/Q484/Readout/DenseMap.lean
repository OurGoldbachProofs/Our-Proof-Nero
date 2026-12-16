import Q484.Geometry.Zariski

open CategoryTheory AlgebraicGeometry Q484.Geometry
open CategoryTheory.Limits

namespace Q484.Readout

set_option backward.isDefEq.respectTransparency false in
theorem denseMap_ext {K : Type} [Field K] {A B : Over (Spec (.of K))}
    [IsReduced A.left] [IsSeparated B.hom] (φ ψ : A ⟶ B)
    (x : ℤ → (fieldSource K ⟶ A))
    (hd : DenseRange (fun n => pointSupport A (x n)))
    (he : ∀ n, x n ≫ φ = x n ≫ ψ) : φ = ψ := by
  have h (n : ℤ) : (x n).left ≫ φ.left = (x n).left ≫ ψ.left :=
    congrArg (fun f : fieldSource K ⟶ B => f.left) (he n)
  have : IsDominant (equalizer.ι φ.left ψ.left) := by
    constructor
    intro y
    refine closure_mono ?_ (hd y)
    rintro _ ⟨n, rfl⟩
    refine ⟨(equalizer.lift (x n).left (h n)) (⊥ : PrimeSpectrum K), ?_⟩
    change (equalizer.lift (x n).left (h n) ≫ equalizer.ι φ.left ψ.left)
      (⊥ : PrimeSpectrum K) = _
    rw [equalizer.lift_ι]
    rfl
  apply Over.OverMorphism.ext
  exact ext_of_isDominant_of_isSeparated B.hom ((Over.w φ).trans (Over.w ψ).symm)
    (equalizer.ι φ.left ψ.left) (equalizer.condition φ.left ψ.left)

end Q484.Readout
