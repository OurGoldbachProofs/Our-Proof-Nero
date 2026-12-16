import Q484.Rank.AffineIdeal

namespace Q484.Rank
open MvPolynomial Matrix

variable {K L I J J' : Type*} [Field K] [Field L] [Algebra K L]
  [Fintype I] [Fintype J] [Fintype J']

theorem affine_mem_range_iff (A : Matrix I J K) (b t : I → K) :
    t ∈ Set.range (fun x => b + A *ᵥ x) ↔
      Ideal.span (affineEquation b '' {v | v ᵥ* A = 0}) ≤
        RingHom.ker (aeval t : MvPolynomial I K →ₐ[K] K) := by
  classical
  obtain ⟨B, h⟩ := matrixSplit A
  constructor
  · rintro ⟨x, rfl⟩
    rw [← affineIdeal A B h b]
    intro p hp
    change aeval (affineImagePoly A b) p = 0 at hp
    change aeval (b + A *ᵥ x) p = 0
    have he : b + A *ᵥ x = fun i => aeval x (affineImagePoly A b i) := by
      funext i
      simp [affineImagePoly, mulVec, dotProduct]
    rw [he, ← MvPolynomial.comp_aeval_apply (affineImagePoly A b) (aeval x) p, hp, map_zero]
  · intro ht
    refine ⟨B *ᵥ (t - b), ?_⟩
    change b + A *ᵥ (B *ᵥ (t - b)) = t
    rw [mulVec_mulVec]
    funext i
    let v : I → K := Pi.single i 1
    have hv : (v - v ᵥ* (A * B)) ᵥ* A = 0 := by
      rw [sub_vecMul, vecMul_vecMul, h, sub_self]
    have hz : aeval t (affineEquation b (v - v ᵥ* (A * B))) = 0 :=
      ht (Ideal.subset_span ⟨_, hv, rfl⟩)
    have hd : (v - v ᵥ* (A * B)) ⬝ᵥ (t - b) = 0 := by
      simpa [affineEquation, dotProduct] using hz
    rw [sub_dotProduct, ← dotProduct_mulVec] at hd
    simp only [v, single_dotProduct, one_mul, Pi.sub_apply] at hd
    change b i + ((A * B) *ᵥ (t - b)) i = t i
    exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp (sub_eq_zero.mp hd)).symm

theorem affine_unique (A : Matrix I J K) (A' : Matrix I J' K) (b b' : I → K) (y : I → L)
    (h : RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] L) =
      Ideal.span (affineEquation b '' {v | v ᵥ* A = 0}))
    (h' : RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] L) =
      Ideal.span (affineEquation b' '' {v | v ᵥ* A' = 0})) :
    Set.range (fun x => b + A *ᵥ x) = Set.range (fun x => b' + A' *ᵥ x) := by
  ext t
  rw [affine_mem_range_iff, affine_mem_range_iff, ← h, ← h']

end Q484.Rank
