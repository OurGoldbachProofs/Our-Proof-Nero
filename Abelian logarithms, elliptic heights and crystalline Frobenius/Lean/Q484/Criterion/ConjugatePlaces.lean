import Q484.Tensor.Comparison
import Mathlib

namespace Q484.Criterion

variable {F : Type*} [Field F] [Algebra ℚ F]

noncomputable def conjEmbedding (σ : F →ₐ[ℚ] ℂ) : F →ₐ[ℚ] ℂ :=
  (Complex.conjAe.restrictScalars ℚ).toAlgHom.comp σ

theorem conjEmbedding_apply (σ : F →ₐ[ℚ] ℂ) (x : F) :
    conjEmbedding σ x = star (σ x) := rfl

theorem conjEmbedding_involutive (F : Type*) [Field F] [Algebra ℚ F] :
    Function.Involutive (fun σ : F →ₐ[ℚ] ℂ => conjEmbedding σ) := by
  intro σ
  ext x : 1
  exact star_star (σ x)

@[simp] theorem conjEmbedding_twice (σ : F →ₐ[ℚ] ℂ) :
    conjEmbedding (conjEmbedding σ) = σ := conjEmbedding_involutive F σ

theorem conjEmbedding_ne (i : F) (hi : i ^ 2 = -1) (σ : F →ₐ[ℚ] ℂ) :
    conjEmbedding σ ≠ σ := by
  intro heq
  have h := congrArg (fun τ : F →ₐ[ℚ] ℂ => (τ i).im) heq
  change -(σ i).im = (σ i).im at h
  have him : (σ i).im = 0 := by linarith
  have hs : σ i ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
  have hr := congrArg Complex.re hs
  simp [pow_two, Complex.mul_re, him] at hr
  nlinarith [sq_nonneg (σ i).re]

def saturatedGood (good : (F →ₐ[ℚ] ℂ) → Prop) (σ : F →ₐ[ℚ] ℂ) : Prop :=
  good σ ∨ good (conjEmbedding σ)

@[simp] theorem saturatedGood_conj (good : (F →ₐ[ℚ] ℂ) → Prop) (σ : F →ₐ[ℚ] ℂ) :
    saturatedGood good (conjEmbedding σ) ↔ saturatedGood good σ := by
  simp only [saturatedGood, conjEmbedding_twice, or_comm]

theorem saturatedGood_weight (s : Finset (F →ₐ[ℚ] ℂ))
    (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good] [DecidablePred (saturatedGood good)]
    (w : (F →ₐ[ℚ] ℂ) → ℝ) (hw : ∀ σ ∈ s, 0 ≤ w σ) :
    ∑ σ ∈ s.filter good, w σ ≤ ∑ σ ∈ s.filter (saturatedGood good), w σ := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro σ h
    obtain ⟨hs, hg⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨hs, Or.inl hg⟩
  · intro σ h _
    exact hw σ (Finset.mem_filter.mp h).1

theorem saturatedGood_sample_weight (s : Finset (F →ₐ[ℚ] ℂ))
    (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good] [DecidablePred (saturatedGood good)]
    (deg : (F →ₐ[ℚ] ℂ) → ℝ) (d base localDeg threshold : ℝ)
    (hd : 0 < d) (hb : 0 < base) (hw : ∀ σ ∈ s, 0 ≤ deg σ)
    (htower : (∑ σ ∈ s.filter good, deg σ) * base = localDeg * d)
    (hsmall : threshold * base < localDeg) :
    threshold < ∑ σ ∈ s.filter (saturatedGood good), deg σ / d :=
  (Q484.Tensor.sample_weight_gt (s.filter good) deg d base localDeg threshold
    hd hb htower hsmall).trans_le
      (saturatedGood_weight s good (fun σ => deg σ / d) fun σ h => div_nonneg (hw σ h) hd.le)

end Q484.Criterion
