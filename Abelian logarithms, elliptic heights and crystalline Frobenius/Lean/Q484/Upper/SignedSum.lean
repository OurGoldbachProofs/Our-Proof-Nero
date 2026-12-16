import Q484.Upper.Expansion
import Q484.Upper.RealPair
import Q484.Upper.PowerModels

namespace Q484.Upper
open Q484.Criterion Q484.Spectral Finset
open scoped Classical

variable {K G J : Type} [Field K] [NumberField K] [Fintype J]

noncomputable def signedWeights (f : G → (K →ₐ[ℚ] ℂ)) (s : Finset G) (ξ : K)
    (u : ↥s × Bool) : ℂ :=
  if u.2 then -(f u.1.val ξ) else -star (f u.1.val ξ)

noncomputable def signedArrays (Z : G → J → ℂ) (s : Finset G) (u : ↥s × Bool) : J → ℂ :=
  if u.2 then Z u.1.val else fun j => star (Z u.1.val j)

theorem signedWeights_bound (f : G → (K →ₐ[ℚ] ℂ)) (s : Finset G) (ξ : K) (B : ℝ)
    (h : ∀ g ∈ s, ‖f g ξ‖ ≤ B) (u : ↥s × Bool) : ‖signedWeights f s ξ u‖ ≤ B := by
  unfold signedWeights
  split <;> simpa using h u.1.val u.1.property

theorem conjugatePower (v : J → ℂ) (t : ℕ) :
    powerVector (fun j => star (v j)) t = conjugateModel (powerVector v t) := by
  ext j : 1
  change (∏ k, star (v (j k))) = star (∏ k, v (j k))
  exact (map_prod (starRingEnd ℂ) (fun k => v (j k)) Finset.univ).symm

theorem signedSum (f : G → (K →ₐ[ℚ] ℂ)) (s : Finset G)
    (Z : G → J → ℂ) (t : ℕ) (ξ : K) :
    (∑ u : ↥s × Bool, signedWeights f s ξ u • powerVector (signedArrays Z s u) t) =
      -(∑ g ∈ s, (f g ξ • powerVector (Z g) t +
        star (f g ξ) • conjugateModel (powerVector (Z g) t))) := by
  rw [Fintype.sum_prod_type, ← Finset.sum_attach s (fun g =>
    f g ξ • powerVector (Z g) t + star (f g ξ) • conjugateModel (powerVector (Z g) t)),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro g _
  rw [Fintype.sum_bool]
  simp only [signedWeights, signedArrays, Bool.false_eq_true, if_true, if_false, neg_smul,
    neg_add, conjugatePower]
  <;> abel

theorem signedSum_real (f : G → (K →ₐ[ℚ] ℂ)) (hf : Function.Injective f)
    (i : K) (hi : ∀ g, f g i = Complex.I) (s : Finset G)
    (Z : G → J → ℂ) (t : ℕ) (ξ : K)
    (models : (K →ₐ[ℚ] ℂ) → EuclideanSpace ℂ (Fin t → J))
    (hm : ∀ g ∈ s, models (f g) = powerVector (Z g) t)
    (hc : ∀ g ∈ s, models (conjEmbedding (f g)) = conjugateModel (powerVector (Z g) t))
    (hout : ∀ v ∉ paired f s, models v = 0) :
    let y := ∑ u : ↥s × Bool, signedWeights f s ξ u • powerVector (signedArrays Z s u) t
    y = traceVector (fun j => (y j).re) := by
  have h := pairedNegSum_real f s (fun g => powerVector (Z g) t) models hm hc hout ξ
  rw [paired_expansion f hf i hi s _ models hm hc hout ξ, ← signedSum] at h
  exact h

end Q484.Upper

