import Q484.Geometry.GlobalCover
import Q484.Geometry.CyclicMultiple

open CategoryTheory AlgebraicGeometry Filter Topology Q484.Main
open scoped CategoryTheory.MonObj
namespace Q484.Geometry
noncomputable section
attribute [local instance] VectorExtension.ambientTopology

variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A)

theorem VectorExtension.independent_of_dense_grids
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CompleteSpace L]
    {d : ℕ} (C : E.parameters (Fin d)) (good : E.goodParameters C)
    (levels : ∀ log : E.points →+ (Fin d → L), E.normalizedLog p C log →
      ∃ W ∈ 𝓝 (0 : E.ambientPoints L), ∀ y : E.points,
        restrictPoints E.total (fieldPointArrow K L) y ∈ W →
        DenseRange (fun n : ℤ => pointSupport A.variety
          (n • E.project (fieldSource K) y).toMul) →
        ∃ (τ : ℂ) (M : Matrix (Fin d) (Fin d) ℂ) (b : Fin d → ℂ),
          τ ≠ 0 ∧ HasGridLevels (log y) τ M b) :
    ∃ log : E.points →+ (Fin d → L), E.normalizedLog p C log ∧
      ∀ x : E.points, A.cyclicDense (E.project (fieldSource K) x) →
        AlgebraicIndependent K (log x) := by
  obtain ⟨log,hn,_⟩ := E.exists_unique_normalizedLog (L := L) p C good
  obtain ⟨W,hw,hgrid⟩ := levels log hn
  obtain ⟨H,ho,hs⟩ := E.regular_open_subgroup_basis p L C good W hw
  refine ⟨log,hn,fun x hx => ?_⟩
  obtain ⟨m,hm,hxm⟩ := E.cover_open_subgroup p H ho x
  have hd : A.cyclicDense (E.project (fieldSource K) (m • x)) := by
    rw [map_nsmul]
    exact A.cyclicDense_nsmul hx hm
  obtain ⟨τ,M,b,hτ,hlev⟩ := hgrid (m • x) (by rw [map_nsmul]; exact hs hxm)
    ((A.cyclicDense_iff_denseRange _).mp hd)
  have he : log (m • x) = fun i => ((m : ℚ) : L) * log x i := by
    funext i
    simp [map_nsmul, nsmul_eq_mul]
  rw [he] at hlev
  exact (independent_of_levels K (log x) (m : ℚ) (Nat.cast_ne_zero.mpr hm.ne')
    (Function.Embedding.refl (Fin d)) (U := M) (b := b) hτ hlev).1

end
end Q484.Geometry
