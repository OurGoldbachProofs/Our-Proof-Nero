import Q484.PositiveSection.Bounded
import Q484.PositiveSection.Transition
namespace Q484.PositiveSection
open Q484.Geometry MvPolynomial
open scoped Classical
variable {K I B G : Type} [Field K] [Algebra K ℂ] [CommRing B] [Algebra K B]
    [Fintype I] [DecidableEq I]

def omitted (i j : I) : Option {k : I // k ≠ j} :=
  if h : i = j then none else some ⟨i,h⟩

theorem cover_by_maximal (i : I) (b : {k : I // k ≠ i} → B)
    (R : I → Type) [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
    (q : ∀ j, MvPolynomial {k : I // k ≠ j} K →ₐ[K] R j)
    (S : (B →ₐ[K] ℂ) → G) (s : ∀ j, (R j →ₐ[K] ℂ) → G)
    (trans : ∀ (φ : B →ₐ[K] ℂ) (r : I → ℂ), r i = 1 →
      (∀ k, φ (b k) = r k.val) → ∀ j, r j ≠ 0 →
      ∃ ψ : R j →ₐ[K] ℂ, (∀ k, ψ (q j (X k)) = r k.val / r j) ∧ s j ψ = S φ) :
    ∀ φ, ∃ j x, ‖chartH (q j) (omitted i j) x‖ = ‖frame b φ‖ ∧
      s j (boundedEval (q j) x) = S φ := by
  intro φ
  let r : I → ℂ := fun k => if h : k = i then 1 else φ (b ⟨k,h⟩)
  have hi : r i = 1 := by simp [r]
  have hr (k : {k : I // k ≠ i}) : φ (b k) = r k.val := by simp [r,k.property]
  obtain ⟨j, hj, hmax⟩ := maximal_ratio i r hi
  obtain ⟨ψ, hψ, hs⟩ := trans φ r hi hr j hj
  obtain ⟨x, hx⟩ := boundedSpec_of_eval (q j) ψ (fun k => by rw [hψ]; exact hmax k.val)
  refine ⟨j, x, ?_, by rw [hx,hs]⟩
  have hz (k) : chartRatios (q j) x k = r k.val / r j := by rw [chartRatios,hx,hψ]
  have he : Option.elim (omitted i j) 1 (chartRatios (q j) x) = (r j)⁻¹ := by
    by_cases h : i = j
    · subst j
      simp [omitted,Option.elim,hi]
    · simp [omitted,h,Option.elim,hz,hi]
  rw [chartH,he,chartScale]
  exact transition_norm i j b φ (chartRatios (q j)) x r hi hr hj hz
end Q484.PositiveSection

