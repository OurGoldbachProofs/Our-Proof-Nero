import Q484.Upper.Models
import Q484.Criterion.TraceApprox

namespace Q484.Upper
open Q484.Criterion Finset
open scoped Classical

variable {K G J : Type} [Field K] [NumberField K] [Fintype J]

private theorem pairedEvalSum {ι : Type} (s : Finset ι)
    (z : ι → EuclideanSpace ℂ J) (j : J) :
    (∑ i ∈ s, z i) j = ∑ i ∈ s, z i j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert, hi, ih]

variable (f : G → (K →ₐ[ℚ] ℂ)) (s : Finset G)
    (Z : G → EuclideanSpace ℂ J) (models : (K →ₐ[ℚ] ℂ) → EuclideanSpace ℂ J)
    (hm : ∀ g ∈ s, models (f g) = Z g)
    (hc : ∀ g ∈ s, models (conjEmbedding (f g)) = conjugateModel (Z g))
    (hout : ∀ v ∉ paired f s, models v = 0)

include hm hc hout

theorem pairedModel_star (v : K →ₐ[ℚ] ℂ) (j : J) :
    star (models v j) = models (conjEmbedding v) j := by
  by_cases hv : v ∈ paired f s
  · rcases mem_union.mp hv with hv | hv
    · obtain ⟨g, hg, rfl⟩ := mem_image.mp hv
      rw [hm g hg, hc g hg]
      rfl
    · obtain ⟨g, hg, rfl⟩ := mem_image.mp hv
      rw [conjEmbedding_twice, hm g hg, hc g hg]
      exact star_star (Z g j)
  · have hv' : conjEmbedding v ∉ paired f s := mt (paired_conj f s v).mp hv
    rw [hout v hv, hout _ hv']
    simp

theorem pairedSum_real (ξ : K) :
    (∑ τ : K →ₐ[ℚ] ℂ, τ ξ • models τ) =
      traceVector (fun j => ((∑ τ : K →ₐ[ℚ] ℂ, τ ξ • models τ) j).re) := by
  ext j : 1
  let z := (∑ τ : K →ₐ[ℚ] ℂ, τ ξ • models τ) j
  have hz : star z = z := by
    unfold z
    rw [pairedEvalSum, star_sum]
    let e : Equiv.Perm (K →ₐ[ℚ] ℂ) :=
      ⟨conjEmbedding, conjEmbedding, conjEmbedding_involutive K, conjEmbedding_involutive K⟩
    apply Fintype.sum_equiv e
    intro v
    change star (v ξ * models v j) = conjEmbedding v ξ * models (conjEmbedding v) j
    rw [star_mul, pairedModel_star f s Z models hm hc hout, conjEmbedding_apply, mul_comm]
  have hi := congrArg Complex.im hz
  change -z.im = z.im at hi
  change z = (z.re : ℂ)
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

theorem pairedNegSum_real (ξ : K) :
    -(∑ τ : K →ₐ[ℚ] ℂ, τ ξ • models τ) =
      traceVector (fun j => ((-(∑ τ : K →ₐ[ℚ] ℂ, τ ξ • models τ)) j).re) := by
  rw [pairedSum_real f s Z models hm hc hout ξ]
  ext j : 1
  simp [traceVector]

end Q484.Upper
