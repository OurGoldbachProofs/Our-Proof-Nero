import Q484.Height.Lattice
import Q484.Height.Restriction

namespace Q484.Height
open scoped Matrix

variable {I K L : Type*} [Fintype I] [DecidableEq I]
  [Field K] [Field L] [Algebra K L]

/-- Every vector on the logarithm kernel has tail coordinates in the
pivot basis. The change of basis is the projected integer matrix. -/
theorem kernel_integer_gram [CharZero K] [Nonempty I]
    (f : (Option I → L) →ₗ[L] L)
    (B : LinearMap.BilinForm L (Option I → L))
    (h : Sym2 (Option I) → L)
    (entries : ∀ i j, B (Pi.single i 1) (Pi.single j 1) = h s(i,j))
    (hi : AlgebraicIndependent K (Sum.elim (fun i => f (Pi.single i 1)) h))
    (J : Matrix I I ℤ) (hJ : J.det ≠ 0)
    (v : I → Option I → L) (hv : ∀ j, f (v j) = 0)
    (tail : ∀ i j, v j (some i) = (J i j : L)) :
    Transcendental (IntermediateField.adjoin K (Set.range fun i => f (Pi.single i 1)))
      (Matrix.of fun i j => B (v i) (v j)).det := by
  have hf : f (Pi.single none 1) ≠ 0 := by
    have ht : Transcendental K (f (Pi.single none 1)) := hi.transcendental (.inl none)
    intro hz
    rw [hz] at ht
    exact ht (show IsIntegral K (0 : L) from isIntegral_zero).isAlgebraic
  let e := logKernelBasis f hf
  have decomp (j : I) : v j = ∑ i, (J i j : L) • (e i).val := by
    let x : LinearMap.ker f := ⟨v j, hv j⟩
    have hx : x = ∑ i, (J i j : L) • e i := by
      apply kernel_tail_injective f hf
      funext k
      change v j (some k) = ((∑ i, (J i j : L) • e i : LinearMap.ker f).val) (some k)
      rw [tail]
      simp [e, logKernelBasis_apply, Finset.sum_apply, Pi.single_apply]
    exact (congrArg Subtype.val hx).trans (by simp [Submodule.coe_sum])
  have ht := integer_gram_det_transcendental _ (kernel_gram_transcendental f B h entries hi hf) J hJ
  let G := Matrix.of fun i j => B (e i).val (e j).val
  let D := (Int.castRingHom L).mapMatrix J
  have gram : (Matrix.of fun i j => B (v i) (v j)) = Dᵀ * G * D := by
    ext i j
    rw [Matrix.of_apply, decomp i, decomp j]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, G, D, RingHom.mapMatrix_apply,
      Matrix.map_apply, Int.coe_castRingHom]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [gram]
  exact ht

end Q484.Height
