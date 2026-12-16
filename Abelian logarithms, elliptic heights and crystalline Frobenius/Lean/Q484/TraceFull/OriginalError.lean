import Q484.Criterion.StreamReal

namespace Q484.TraceFull
open Q484.Criterion Q484.Spectral Q484.Tensor

set_option maxHeartbeats 1000000 in
/-- Tensorizing the entrywise consequences of the initial Frobenius estimate.
The reference entries can be any real numbers of absolute value at most one. -/
theorem original_real_bounds {F U V : Type} [Field F] [NumberField F]
    [Fintype U] [Fintype V] (t : ℕ) (M : Matrix U V F)
    (A : ((Fin t → U) × (Fin t → V)) → F)
    (hA : ∀ j, A j = ∏ k, M (j.1 k) (j.2 k))
    (σ₀ : F →ₐ[ℚ] ℂ) (D : Matrix U V ℝ)
    (Y : ((Fin t → U) × (Fin t → V)) → ℝ)
    (hY : ∀ j, Y j = ∏ k, D (j.1 k) (j.2 k))
    (hD : ∀ u v, ‖(D u v : ℂ)‖ ≤ 1)
    {B ε : ℝ} (hB : 1 ≤ B) (he : 0 ≤ ε)
    (size : ∀ (σ : F →ₐ[ℚ] ℂ) u v, ‖σ (M u v)‖ ≤ B)
    (err : ∀ u v, ‖(D u v : ℂ) - σ₀ (M u v)‖ ≤ ε) :
    ‖traceVector Y - traceVector (fun j => (σ₀ (A j)).re)‖ ≤
      Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) * (t * ε * (1 + ε) ^ t) ∧
    ∀ σ, ‖embeddedArray A σ‖ ≤
      Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) * B ^ t := by
  have hb : 0 ≤ B := zero_le_one.trans hB
  constructor
  · apply corrected_frob_bound _ _ (by positivity)
    intro x
    change ‖(Y x : ℂ) - ((σ₀ (A x)).re : ℂ)‖ ≤ _
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h := Complex.abs_re_le_norm ((Y x : ℂ) - σ₀ (A x))
    rw [Complex.sub_re, Complex.ofReal_re] at h
    refine h.trans ?_
    rw [hY, Complex.ofReal_prod, hA, map_prod]
    apply corrected_product_error (show 1 ≤ 1 + ε by linarith) he
    · exact fun k => (hD _ _).trans (by linarith)
    · intro k
      have ht := norm_sub_le (D (x.1 k) (x.2 k) : ℂ)
        ((D (x.1 k) (x.2 k) : ℂ) - σ₀ (M (x.1 k) (x.2 k)))
      rw [sub_sub_cancel] at ht
      exact ht.trans (add_le_add (hD _ _) (err _ _))
    · exact fun k => err _ _
  · intro σ
    have hh := corrected_frob_bound (embeddedArray A σ) 0 (b := B ^ t) (by positivity)
    rw [sub_zero] at hh
    apply hh
    intro x
    change ‖σ (A x) - 0‖ ≤ _
    rw [sub_zero, hA, map_prod, norm_prod]
    calc
      _ ≤ ∏ _k : Fin t, B := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
        exact fun _ _ => size σ _ _
      _ = _ := by simp

end Q484.TraceFull
