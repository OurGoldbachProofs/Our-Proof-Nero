import Q484.Geometry.Milne
import Q484.Geometry.OrbitSupport

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Mixed

theorem dense_multiple {K : Type} [Field K] (A : AbelianVariety K)
    (h : A.MilneFiniteFlat) (P : A.points)
    (dense : DenseRange (fun m : ℤ => pointSupport A.variety (m • P).toMul))
    (n : ℕ) (hn : 0 < n) :
    DenseRange (fun m : ℤ => pointSupport A.variety (m • (n • P)).toMul) := by
  obtain ⟨hf, hflat⟩ := h n hn
  have := A.finite_flat_onto (A.multiplication n).left
  apply dense_iff_inter_open.mpr
  intro U hu hU
  obtain ⟨x, hx⟩ := hU
  obtain ⟨y, rfl⟩ := (A.multiplication n).left.surjective x
  obtain ⟨_, hy, m, rfl⟩ := dense_iff_inter_open.mp dense
    ((A.multiplication n).left ⁻¹' U)
    (hu.preimage (Scheme.Hom.continuous _)) ⟨y, hx⟩
  refine ⟨_, ?_, m, rfl⟩
  change pointSupport A.variety (m • (n • P)).toMul ∈ U
  rw [smul_comm m n P]
  have he := A.multiplication_apply n (m • P)
  rw [natCast_zsmul] at he
  rw [← he]
  exact hy

end Q484.Mixed

