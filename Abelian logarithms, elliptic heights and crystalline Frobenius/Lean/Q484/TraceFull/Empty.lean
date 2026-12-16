import Q484.TraceFull.Conclusion
import Q484.Spectral.Dyadic

namespace Q484.TraceFull
open NumberField Q484.Criterion Q484.Spectral
open scoped NumberField Classical

variable {F U V L : Type} [Field F] [NumberField F] [Fintype U] [Fintype V]
  [Fintype L] [IsEmpty L] {Z : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

theorem emptyTrace {q t : ℕ} {places : Finset (Ideal (𝓞 F))}
    {P R B C u a₀ : ℝ} {good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop}
    {coord : U → V → Z →L[ℂ] ℂ} {Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Z}
    {reference : ((Fin t → U) × (Fin t → V)) → ℝ}
    (conclusion : TraceConclusion q t places P R B C u a₀ good coord Y reference)
    (hq : 0 < q) (hsmall : a₀ + (2 : ℝ) ^ (-(u ^ 390)) < 1)
    (hone : ∃ j, reference j = 1) : False := by
  obtain ⟨lift,G,_,hG,herr⟩ := conclusion
  obtain ⟨j,hj⟩ := hone
  have hz : traceVector (0 : ((Fin t → U) × (Fin t → V)) → ℝ) = 0 := by
    ext i : 1
    simp [traceVector]
  have he : frob (reference - G) ≤ a₀ + (2 : ℝ) ^ (-(u ^ 390)) := by
    simpa [hz] using herr 0
  have h := he.trans_lt hsmall
  unfold frob at h
  rw [Real.sqrt_lt (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num),
    one_pow] at h
  have bound := lt_of_le_of_lt
    (Finset.single_le_sum (f := fun i => (reference i - G i)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) h
  refine rounded_ne_zero reference G 0 j hj q hq (hG j) ?_ rfl
  rw [Pi.zero_apply, sub_zero]
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

end Q484.TraceFull
