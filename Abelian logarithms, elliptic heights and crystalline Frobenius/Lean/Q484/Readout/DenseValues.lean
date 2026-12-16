import Q484.Geometry.Zariski
import Q484.Geometry.Points
import Q484.Local.GraphClosure

open CategoryTheory AlgebraicGeometry Q484.Geometry
open CategoryTheory.Limits

namespace Q484.Readout

set_option backward.isDefEq.respectTransparency false in
theorem denseValues_ext {K : Type} [Field K] {A B : Over (Spec (.of K))}
    [IsSeparated B.hom] (φ ψ : A ⟶ B)
    (x : ℤ → (fieldSource K ⟶ A))
    (hd : DenseRange (fun n => pointSupport A (x n)))
    (he : ∀ n, x n ≫ φ = x n ≫ ψ)
    {L : Type} [Field L] [Algebra K L] (y : Over.mk (fieldSpecMap K L) ⟶ A) :
    y ≫ φ = y ≫ ψ := by
  let i := pullback.lift (𝟙 A.left) φ.left (Category.id_comp (φ.left ≫ B.hom))
  let j := pullback.lift (𝟙 A.left) ψ.left
    ((Category.id_comp (φ.left ≫ B.hom)).trans ((Over.w φ).trans (Over.w ψ).symm))
  have hc : IsClosed (j ⁻¹' Set.range i) :=
    (Scheme.Hom.isClosedEmbedding i).isClosed_range.preimage j.continuous
  have hall : ∀ a : A.left, j a ∈ Set.range i := by
    intro a
    apply closure_minimal _ hc (hd a)
    rintro _ ⟨n, rfl⟩
    have h : (x n).left ≫ φ.left = (x n).left ≫ ψ.left :=
      congrArg (fun f : fieldSource K ⟶ B => f.left) (he n)
    have e : (x n).left ≫ i = (x n).left ≫ j := by
      apply pullback.hom_ext <;> simp [i, j, h]
    exact ⟨pointSupport A (x n), congrArg
      (fun f : Spec (.of K) ⟶ pullback (φ.left ≫ B.hom) B.hom =>
        f (⊥ : PrimeSpectrum K)) e⟩
  let t : Spec (.of L) ⟶ A.left := y.left
  have hr : Set.range (t ≫ j) ⊆ Set.range i := by
    rintro _ ⟨p, rfl⟩
    exact hall (t p)
  apply Over.OverMorphism.ext
  change t ≫ φ.left = t ≫ ψ.left
  simpa [j] using Q484.Local.graph_range_eq φ.left B.hom (t ≫ j) hr

end Q484.Readout
