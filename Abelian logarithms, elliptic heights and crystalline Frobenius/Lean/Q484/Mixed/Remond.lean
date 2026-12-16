import Q484.Mixed.KernelIntersection
import Q484.Mixed.VectorEmbedding

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open Q484.Geometry Q484.Readout

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} (E : VectorExtension A) (T : Type) [Fintype T]

/-- The lower inclusion of CD Theorem 17, with the intersection of
kernels (7.1) at the marked point. When applied to a number field and
its algebraic closure, the fixed multiplier is Δ times the exponent b. -/
def RemondLower (R : E.points × Additive (T → Kˣ)) (c : ℕ)
    (Ω : Type) [Field Ω] [Algebra K Ω] : Prop :=
  ∀ (N : ℕ), N ≠ 0 → ∀ q : productPoints A T Ω,
    N • q = extendMarked A T (E.project (fieldSource K) R.1, R.2) →
    ∀ t : productPoints A T Ω, N • t = 0 →
    (∀ f : BlockEnd A T, f.eval (L := K)
      (A.extend K (E.project (fieldSource K) R.1), R.2) = 0 → f.eval t = 0) →
    ∃ σ : Ω ≃ₐ[K] Ω,
      (∀ y : productPoints A T Ω, N • y = 0 → act A T σ y = y) ∧
      act A T σ q = q + c • t

theorem remond_full [AlgebraicGeometry.IsIntegral A.variety.left]
    {N c : ℕ} [NeZero N] (R : E.points × Additive (T → Kˣ))
    (dense : DenseRange (fun n : ℤ =>
      (n • A.extend K (E.project (fieldSource K) R.1)).toMul.left (⊥ : PrimeSpectrum K)))
    (hind : ∀ z : T → ℤ, (∏ i, (R.2.toMul i : K) ^ z i) = 1 → z = 0)
    (cd : RemondLower E T R c L)
    (Q : vectorPoints E T L) (hQ : N • Q = vectorMarked E T R) :
    ∀ t : productPoints A T L, N • t = 0 → ∃ σ : L ≃ₐ[K] L,
      (∀ y : productPoints A T L, N • y = 0 → act A T σ y = y) ∧
      act A T σ (vectorProject E T Q) = vectorProject E T Q + c • t := by
  intro t ht
  refine cd N (NeZero.ne N) _ ?_ t ht ?_
  · rw [← map_nsmul, hQ, vectorProject_marked]
  · intro f hf
    exact kernel_intersection _ R.2.toMul dense hind f hf t

end Q484.Mixed
