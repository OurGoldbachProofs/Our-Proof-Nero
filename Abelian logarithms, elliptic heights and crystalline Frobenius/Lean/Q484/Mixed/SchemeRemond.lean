import Q484.Mixed.Endomorphism
import Q484.Mixed.Remond

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open Q484.Geometry

variable {K : Type} [Field K] {A : AbelianVariety K}
  (E : VectorExtension A) (T : Type)

/-- CD Theorem 17, lower inclusion, expressed with actual endomorphisms
of the product scheme defined over the ground field. -/
def SchemeRemond (R : E.points × Additive (T → Kˣ)) (c : ℕ)
    (Ω : Type) [Field Ω] [Algebra K Ω] : Prop :=
  ∀ (N : ℕ), N ≠ 0 → ∀ q : productPoints A T Ω,
    N • q = extendMarked A T (E.project (fieldSource K) R.1, R.2) →
    ∀ t : productPoints A T Ω, N • t = 0 →
    (∀ f : ProductEnd A T, f.points K
      (A.extend K (E.project (fieldSource K) R.1), R.2) = 0 → f.points Ω t = 0) →
    ∃ σ : Ω ≃ₐ[K] Ω,
      (∀ y : productPoints A T Ω, N • y = 0 → act A T σ y = y) ∧
      act A T σ q = q + c • t

theorem remond_of_scheme {R : E.points × Additive (T → Kˣ)} {c : ℕ}
    {Ω : Type} [Field Ω] [Algebra K Ω] (cd : SchemeRemond E T R c Ω) :
    RemondLower E T R c Ω := by
  intro N hN q hq t ht h
  refine cd N hN q hq t ht ?_
  intro f hf
  rw [← f.blocks_eval]
  exact h f.blocks ((f.blocks_eval K _).trans hf)

end Q484.Mixed
