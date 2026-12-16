import Q484.Curve.EndPlane
import Q484.Curve.EndIntegral
import Q484.Curve.GaussianIntegral
import Q484.Curve.EndTorsionFree

namespace Q484.Curve
open Module
noncomputable section

theorem gaussianOrder {R : Type} [Ring R] [Module.Finite ℤ R]
    [Nontrivial R] [FiniteDimensional ℚ (TensorProduct ℤ ℚ R)]
    (inj : Function.Injective (Algebra.TensorProduct.includeRight :
      R →ₐ[ℤ] TensorProduct ℤ ℚ R))
    (I : R) (sq : I ^ 2 = -1) (hd : finrank ℚ (TensorProduct ℤ ℚ R) ≤ 2)
    (r : R) : ∃ a b : ℤ, r = a • (1 : R) + b • I := by
  let j : R →ₐ[ℤ] TensorProduct ℤ ℚ R := Algebra.TensorProduct.includeRight
  letI : Nontrivial (TensorProduct ℤ ℚ R) := inj.nontrivial
  have hi : j I ^ 2 = -1 := by rw [← map_pow,sq,map_neg,map_one]
  obtain ⟨φ,hφ,hI⟩ := endPlane_embedding (j I) hi hd
  obtain ⟨⟨x,y⟩,hxy,_⟩ := endPlane_unique (j I) hi hd (j r)
  have he : φ (j r) = (x : AlgebraicClosure ℚ) + y * algebraicI := by
    rw [hxy,map_add,map_mul,φ.commutes,φ.commutes,hI]
    rfl
  have hint : IsIntegral ℤ (φ (j r)) := endIntegral (φ.toRingHom.comp j.toRingHom) r
  rw [he] at hint
  obtain ⟨a,b,ha,hb⟩ := gaussianIntegral x y hint
  refine ⟨a,b,inj (hφ ?_)⟩
  change φ (j r) = φ (j (a • (1 : R) + b • I))
  rw [he,ha,hb,map_add,map_zsmul,map_zsmul,map_one,map_add,map_zsmul,map_zsmul,map_one,hI]
  simp [zsmul_eq_mul]

end
end Q484.Curve
