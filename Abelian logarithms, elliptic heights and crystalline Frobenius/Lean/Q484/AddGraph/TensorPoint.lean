import Q484.AddGraph.TensorGen
import Q484.Local.DualNaturality

open CategoryTheory AlgebraicGeometry Q484.Local
open scoped TensorProduct

namespace Q484.AddGraph

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  (B : Fin 3 → Type) [∀ i, CommRing (B i)] [∀ i, Algebra K (B i)]

/-- The three affine points over the same field define a point on their
product whose three scheme projections recover the specified points. -/
theorem tensorPoint (φ : ∀ i, B i →ₐ[K] L) :
    ∃ ψ : Triple K B →ₐ[K] L, ∀ i,
      chartPull ψ ≫ chartPull (incl (K := K) B i) = chartPull (φ i) := by
  let pair : (B 0 ⊗[K] B 1) →ₐ[K] L :=
    Algebra.TensorProduct.lift (φ 0) (φ 1) (fun _ _ => Commute.all _ _)
  let ψ : Triple K B →ₐ[K] L :=
    Algebra.TensorProduct.lift pair (φ 2) (fun _ _ => Commute.all _ _)
  have h (i : Fin 3) (b : B i) : ψ (incl (K := K) B i b) = φ i b := by
    fin_cases i <;> simp [ψ, pair, Algebra.TensorProduct.lift_tmul]
  refine ⟨ψ, fun i => ?_⟩
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (incl (K := K) B i).toRingHom) =
    Spec.map (CommRingCat.ofHom (φ i).toRingHom)
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  ext b
  exact h i b

end Q484.AddGraph
