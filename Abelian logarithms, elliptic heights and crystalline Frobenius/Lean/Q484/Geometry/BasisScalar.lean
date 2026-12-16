import Q484.Geometry.BasisLog

open CategoryTheory AlgebraicGeometry Module Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.AbelianVariety

variable (A : AbelianVariety ℚ) {n : ℕ} (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin))
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L]

theorem basisLog_algebraMap (x : A.points) (i : Fin n) :
    algebraMap ℚ_[p] L (A.basisLog b p ℚ_[p] x i) = A.basisLog b p L x i := by
  obtain ⟨C,hc,ec⟩ := A.trivialExtension.basisChart b
  have h := A.basisLog_normalized b p ℚ_[p] C hc ec x
  have hL := A.basisLog_normalized b p L C hc ec x
  have ht (y : A.points) (j : Fin n) :
      algebraMap ℚ_[p] L (A.parameterValues (L := ℚ_[p]) C y j) =
        A.parameterValues (L := L) C y j := by
    unfold parameterValues
    split <;> simp
  suffices eq : (fun j => algebraMap ℚ_[p] L (A.basisLog b p ℚ_[p] x j)) =
      A.basisLog b p L x from congrFun eq i
  refine parameterLimit_unique (K := L) p (A.parameterValues C) x ?_ hL
  obtain ⟨a,ha,H⟩ := h
  refine ⟨a,ha,fun m hm => tendsto_pi_nhds.mpr fun j => ?_⟩
  have hj := (continuous_algebraMap ℚ_[p] L).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mp (H m hm) j)
  simpa only [Function.comp_def, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀,
    map_pow, map_natCast, map_nsmul, ht] using hj

end Q484.Geometry.AbelianVariety

