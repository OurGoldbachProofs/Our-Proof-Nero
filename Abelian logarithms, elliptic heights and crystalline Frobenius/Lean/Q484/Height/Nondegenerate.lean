import Q484.Height.Restriction

namespace Q484.Height

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]
  [Fintype ι] [DecidableEq ι]
  (f : (Option ι → L) →ₗ[L] L)
  (B : LinearMap.BilinForm L (Option ι → L))
  (hf : f (Pi.single none 1) ≠ 0)

-- Lines 2368–2383. Restrict both variables to the actual logarithmic kernel.
theorem kernel_nondegenerate_iff :
    (B.restrict (LinearMap.ker f)).Nondegenerate ↔
      (Matrix.of fun i j => B (logKernelBasis f hf i).val
        (logKernelBasis f hf j).val).det ≠ 0 := by
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (logKernelBasis f hf)]
  have he : LinearMap.BilinForm.toMatrix (logKernelBasis f hf)
      (B.restrict (LinearMap.ker f)) =
      Matrix.of fun i j => B (logKernelBasis f hf i).val
        (logKernelBasis f hf j).val := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    <;> rfl
  rw [he]

theorem kernel_degenerate_iff :
    ¬ (B.restrict (LinearMap.ker f)).Nondegenerate ↔
      (Matrix.of fun i j => B (logKernelBasis f hf i).val
        (logKernelBasis f hf j).val).det = 0 := by
  rw [kernel_nondegenerate_iff f B hf, not_ne_iff]

include hf in
theorem kernel_height_nondegenerate
    (h : Sym2 (Option ι) → L)
    (entries : ∀ i j, B (Pi.single i 1) (Pi.single j 1) = h s(i,j))
    (hi : AlgebraicIndependent K (Sum.elim (fun i => f (Pi.single i 1)) h)) :
    (B.restrict (LinearMap.ker f)).Nondegenerate := by
  apply (kernel_nondegenerate_iff f B hf).mpr
  cases isEmpty_or_nonempty ι with
  | inl he => simp
  | inr hn =>
    have ht := kernel_gram_transcendental f B h entries hi hf
    intro hz
    rw [hz] at ht
    apply ht
    exact (show IsIntegral (IntermediateField.adjoin K
      (Set.range fun i => f (Pi.single i 1))) (0 : L) from isIntegral_zero).isAlgebraic

end Q484.Height
