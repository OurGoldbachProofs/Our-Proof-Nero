import Q484.AddSection.BaseBound
import Q484.AddSection.BaseVector
import Q484.AddSection.Multiple
import Q484.AddBounds.StandardVector

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.AddSection
open Q484.Geometry Q484.Main Q484.AddBounds Q484.Projection.ProjectiveChart

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

/-- Uniform complex chart bound for division points of a rational point. -/
theorem archDivision {K I : Type} [Field K] [NumberField K] [Fintype I]
    {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (hs0 : ∀ i (u : fieldSource K ⟶ standardObject A e i),
      u ≫ standardMap A e i = 1 → u ≫ s i = 1) (R : E.points) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ [Algebra K ℂ] (Y : E.ambientPoints ℂ)
      (c : MaxChart e (E.project _ Y)) (n j : ℕ), 0 < n →
      n • Y = j • restrictPoints E.total (fieldPointArrow K ℂ) R →
      j ≤ n → ‖chartVector E e s Y c‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := (standard_vector_places E e he s hs).1
  obtain ⟨B, hB, hb⟩ := baseComplexBound (baseVector E e s R)
  refine ⟨C + (C + B), by linarith, ?_⟩
  intro alg Y c n j hn hx hj
  let P := restrictPoints E.total (fieldPointArrow K ℂ) R
  have hp : ‖defaultVector E e s P‖ ≤ B := by
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hB)).mpr
    intro d
    let t := chosenChart e (E.project _ P)
    exact (congrArg (fun x : ℂ => ‖x‖)
      (baseVector_apply E e s R hs (L := ℂ) t.idx t.mem d)).le.trans (hb t.idx d)
  exact (chart_arch E e s hs0 (zero_le_one.trans hC) h Y c P n j hn hx hj).trans
    (add_le_add le_rfl (add_le_add le_rfl hp))

end Q484.AddSection
