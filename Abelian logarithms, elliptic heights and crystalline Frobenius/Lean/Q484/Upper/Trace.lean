import Q484.Criterion.OriginalCover
import Q484.Criterion.OriginalApprox
import Q484.Spectral.TraceBridge

namespace Q484.Upper

open NumberField Q484.Criterion Q484.Readout
open scoped NumberField

variable {F J : Type} [Field F] [NumberField F] [Fintype J]

/-- The complex alternative of the trace argument. A is the powered array
and Z is the powered model, extended by zero outside the selected pairs. -/
theorem firstTraceApprox (cover : CenteredDiscCover F)
    (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (hI : I ≠ 0)
    (A : J → F) (Y : J → ℝ) (σ₀ : F →ₐ[ℚ] ℂ) (hne : conjEmbedding σ₀ ≠ σ₀)
    (S : Set (F →ₐ[ℚ] ℂ)) (h₀ : σ₀ ∉ S) (h₁ : conjEmbedding σ₀ ∉ S)
    (Z : (F →ₐ[ℚ] ℂ) → EuclideanSpace ℂ J)
    (r : (F →ₐ[ℚ] ℂ) → ℝ) (hr : ∀ σ, r (conjEmbedding σ) = r σ)
    (hc : discCost I ≤ ∑ σ, 1 / (Module.finrank ℚ F : ℝ) * r σ)
    (q : ℕ) (P δ M err : ℝ) (hM : 0 ≤ M) (he : 0 ≤ err)
    (hin : ∀ σ ∈ S, r σ = P / 3 ∧ ‖embeddedArray A σ - Z σ‖ ≤ err)
    (hout : ∀ σ ∉ S, r σ = -(q : ℝ) ∧ Z σ = 0 ∧ ‖embeddedArray A σ‖ ≤ M)
    (realErr : ‖traceVector Y - traceVector (fun j => (σ₀ (A j)).re)‖ ≤ δ) :
    ∃ ξ : F, ξ ∈ I ∧ (∀ σ ∈ S, ‖σ ξ‖ ≤ (2 : ℝ) ^ (P / 3)) ∧
      ‖traceVector Y - rawVector ξ A - (-(∑ σ : F →ₐ[ℚ] ℂ, σ ξ • Z σ))‖ ≤
        δ + (Module.finrank ℚ F : ℝ) *
          ((2 : ℝ) ^ (-(q : ℝ)) * M + (2 : ℝ) ^ (P / 3) * err) := by
  classical
  obtain ⟨ξ, hξ, hdisc⟩ := cover I hI 0 (halfCenter σ₀) r (halfCenter_conj σ₀) hr hc
  have bound (σ : F →ₐ[ℚ] ℂ) (h : σ ∈ S) : ‖σ ξ‖ ≤ (2 : ℝ) ^ (P / 3) := by
    have ha : σ ≠ σ₀ := fun e => h₀ (e ▸ h)
    have hb : σ ≠ conjEmbedding σ₀ := fun e => h₁ (e ▸ h)
    simpa [halfCenter, ha, hb, (hin σ h).1] using hdisc σ
  refine ⟨ξ, by simpa using hξ, bound, ?_⟩
  rw [sub_neg_eq_add, show ∀ a b c : EuclideanSpace ℂ J, a - b + c = a - (b - c)
    from fun a b c => by abel]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (traceVector (fun j => (σ₀ (A j)).re)) _).trans
    (add_le_add realErr ?_)
  rw [norm_sub_rev, ← originalCenter_sum A σ₀ hne,
    rawVector_embedding_sum ξ A (embeddedArray A) (fun _ _ => rfl),
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : F →ₐ[ℚ] ℂ, ((2 : ℝ) ^ (-(q : ℝ)) * M + (2 : ℝ) ^ (P / 3) * err) := by
      apply Finset.sum_le_sum
      intro σ _
      by_cases h : σ ∈ S
      · have ha : σ ≠ σ₀ := fun e => h₀ (e ▸ h)
        have hb : σ ≠ conjEmbedding σ₀ := fun e => h₁ (e ▸ h)
        have hz : originalCenter σ₀ σ = 0 := by simp [originalCenter, ha, hb]
        rw [hz, zero_smul, sub_zero, ← smul_sub, norm_smul]
        exact (mul_le_mul (bound σ h) (hin σ h).2 (norm_nonneg _) (by positivity)).trans
          (le_add_of_nonneg_left (by positivity))
      · obtain ⟨hrσ, hz, hm⟩ := hout σ h
        have hd : ‖σ ξ - originalCenter σ₀ σ‖ ≤ (2 : ℝ) ^ (-(q : ℝ)) := by
          simpa only [hrσ, originalCenter, halfCenter] using hdisc σ
        rw [hz, smul_zero, sub_zero, ← sub_smul, norm_smul]
        exact (mul_le_mul hd hm (norm_nonneg _) (by positivity)).trans
          (le_add_of_nonneg_right (by positivity))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]

open Q484.Spectral

omit [Fintype J] in
theorem firstTraceDivisible (A : J → F) (q : ℕ)
    (D : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
    (clear : ∀ η ∈ D, ∀ j, IsIntegral ℤ (η * A j))
    (ξ : F) (hξ : ξ ∈ FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F))
      ((2 : F) ^ q) * D) (j : J) :
    ∃ n : ℤ, (Algebra.trace ℚ F (ξ * A j) : ℝ) = 2 ^ q * (n : ℝ) := by
  obtain ⟨η, hη, rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hξ
  exact Q484.Local.trace_two_pow_integral q (mul_assoc _ _ _) (clear η hη j)

omit [Fintype J] in
theorem firstTraceLocal (A : J → F) (q : ℕ)
    (D : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
    (clear : ∀ η ∈ D, ∀ j, IsIntegral ℤ (η * A j))
    (ξ : F) (hξ : ξ ∈ FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F))
      ((2 : F) ^ q) * D) (j : J) (R : Subring F)
    (hR : ∀ x : 𝓞 F, algebraMap (𝓞 F) F x ∈ R) :
    localMultiple (2 ^ q) (R : Set F) (ξ * A j) := by
  obtain ⟨η, hη, rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hξ
  exact ⟨η * A j, hR ⟨η * A j, clear η hη j⟩, mul_assoc _ _ _⟩

theorem firstTraceFrob (A : J → F) (ξ : F) (Y rounded : J → ℝ)
    (Z : EuclideanSpace ℂ J) {a b tol : ℝ}
    (ha : ‖traceVector Y - rawVector ξ A - Z‖ ≤ a)
    (hb : ‖Z - traceVector rounded‖ ≤ b) (budget : a + b ≤ tol) :
    frob (Y - rounded - fun j => (Algebra.trace ℚ F (ξ * A j) : ℝ)) ≤ tol := by
  classical
  have ht : traceVector (fun j => (Algebra.trace ℚ F (ξ * A j) : ℝ)) = rawVector ξ A := by
    ext j : 1
    have he : algebraMap ℚ ℂ (Algebra.trace ℚ F (ξ * A j)) =
        ∑ σ : F →ₐ[ℚ] ℂ, σ ξ * σ (A j) := by
      rw [trace_eq_sum_embeddings ℂ]
      simp only [map_mul]
    simpa [traceVector, rawVector] using he
  have split (x y z : J → ℝ) :
      traceVector (x - y - z) = traceVector x - traceVector y - traceVector z := by
    ext j : 1
    simp [traceVector]
  rw [← traceVector_norm, split, ht]
  have h := (norm_add_le _ _).trans (add_le_add ha hb)
  convert h.trans budget using 2
  abel

end Q484.Upper
