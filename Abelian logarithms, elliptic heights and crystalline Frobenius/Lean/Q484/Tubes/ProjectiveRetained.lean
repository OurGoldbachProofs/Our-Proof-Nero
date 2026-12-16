import Q484.Tubes.ProjectiveCount
import Q484.Tubes.ProjectiveRatio

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace Q484.Tubes
open Q484.Projection.ProjectiveChart Q484.Geometry Q484.Readout Q484.Main

theorem projective_retained {K : Type} [Field K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) {Idx : Type} [Fintype Idx]
    (e : A.variety.left ⟶ space Idx K) (i : Idx)
    {d N : ℕ} {H : Type} [Fintype H] (grid : H ≃ (Fin d → Fin N))
    (u : (Fin d → ℝ) → fieldRows E.total ℂ)
    (b : Fin d → ℝ) (a eps : ℝ) (heps : 0 < eps) {j : H}
    (hj : j ∉ polarRows grid (fun x => projectiveNorm (projectPoint E e (u x)) i) b a eps)
    (y : Fin d → ℝ) (t : ℝ) (ht : |a-t| ≤ eps)
    (hy : dist (fun k => (grid j k).val / (N : ℝ)) y ≤ eps) :
    ∃ h : inChart (projectPoint E e (u (y + t • b))) i,
      ∀ k, ‖affineCoord (projectPoint E e (u (y + t • b))) i h k‖ ≤ 1 / eps := by
  exact projectiveNorm_chart_bound _ i heps
    (retained grid (fun x => projectiveNorm (projectPoint E e (u x)) i)
      b a eps hj y t ht hy).le

end Q484.Tubes

