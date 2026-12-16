import Q484.Rank.StructuralRank

namespace Q484.Rank
open MvPolynomial

variable {F ρ J : Type*} [Field F] [CharZero F] [Fintype ρ] [Fintype J]

theorem rational_hull_base (E : Type*) [Field E] [CharZero E] [Algebra F E]
    (Y : Matrix ρ J F) : matrixHull ℚ (fun ij : ρ × J => algebraMap F E (Y ij.1 ij.2)) =
    matrixHull ℚ (fun ij : ρ × J => Y ij.1 ij.2) := by
  have h (a : ρ × J → ℚ) :
      (∑ ij, algebraMap ℚ E (a ij) * algebraMap F E (Y ij.1 ij.2)) = 0 ↔
      (∑ ij, algebraMap ℚ F (a ij) * Y ij.1 ij.2) = 0 := by
    constructor
    · intro ha
      apply (algebraMap F E).injective
      simpa only [map_sum, map_mul, ← IsScalarTower.algebraMap_apply ℚ F E, map_zero] using ha
    · intro ha
      simpa only [map_sum, map_mul, ← IsScalarTower.algebraMap_apply ℚ F E, map_zero]
        using congrArg (algebraMap F E) ha
  ext v
  simp only [matrixHull_mem, h]

theorem rank_base (E : Type*) [Field E] [CharZero E] [Algebra F E]
    (Y : Matrix ρ J F) : (Y.map (algebraMap F E)).rank = Y.rank := by
  let u : Empty → E := Empty.elim
  let v : Empty → F := Empty.elim
  have hu : AlgebraicIndependent F u := algebraicIndependent_empty_type
  have hv : AlgebraicIndependent F v := algebraicIndependent_empty_type
  let M : Matrix ρ J (MvPolynomial Empty F) := Y.map C
  have hE : M.map (aeval u) = Y.map (algebraMap F E) := by
    ext i j
    simp [M]
  have hF : M.map (aeval v) = Y := by
    ext i j
    simp [M]
  have h := Curve.generic_rank_eq M hu hv
  rwa [hE, hF] at h

end Q484.Rank
