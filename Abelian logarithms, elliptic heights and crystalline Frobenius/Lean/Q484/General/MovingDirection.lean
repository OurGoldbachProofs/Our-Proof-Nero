import Q484.Compression.ExpandMatrix
import Q484.Compression.FullDirection
import Q484.Criterion.CommonDenominator

namespace Q484.General
open Q484.Compression Matrix
open scoped Classical
noncomputable section

variable {R S σ U : Type*} [CommRing R] [CommRing S] [Fintype σ] [DecidableEq σ]

def expandMatrixRing (full : Finset σ) (H : Matrix ↥full U R) :
    Matrix σ (↥(fullᶜ) ⊕ U) R :=
  (fromBlocks (1 : Matrix ↥(fullᶜ) ↥(fullᶜ) R) 0 0 H).submatrix
    (splitCornerEquiv full).symm id

theorem expandMatrixRing_map (full : Finset σ) (H : Matrix ↥full U R) (τ : R →+* S) :
    (expandMatrixRing full H).map τ = expandMatrixRing full (H.map τ) := by
  ext i j : 1
  obtain ⟨x, rfl⟩ := (splitCornerEquiv full).surjective i
  cases x <;> cases j <;>
    simp [expandMatrixRing, Matrix.one_apply, apply_ite τ]

theorem expandMatrixRing_complex (full : Finset σ) (H : Matrix ↥full U ℂ) :
    expandMatrixRing full H = expandMatrix full H := rfl

variable {α γ : Type*} [Fintype α] [Fintype γ] (β : Type*) [Fintype β]

def fullDirectionMatrixRing (h : (α → γ) → R) :
    Matrix ↥(fullSelectionIndices α (β × γ)) (α → β) R :=
  Matrix.of fun q f => if f = (fun a => (fullDirectionChoice q a).1)
    then h (fun a => (fullDirectionChoice q a).2) else 0

theorem fullDirectionMatrixRing_map (h : (α → γ) → R) (τ : R →+* S) :
    (fullDirectionMatrixRing β h).map τ =
      fullDirectionMatrixRing β (fun i => τ (h i)) := by
  ext i j : 1
  simp [fullDirectionMatrixRing, apply_ite τ]

theorem fullDirectionMatrixRing_complex (h : (α → γ) → ℂ) :
    fullDirectionMatrixRing β h = fullDirectionMatrix β h := rfl

variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def movingDirection (h : (α → γ) → R) :=
  expandMatrixRing (fullSelectionIndices α (β × γ)) (fullDirectionMatrixRing β h)

theorem movingDirection_map (h : (α → γ) → R) (τ : R →+* S) :
    (movingDirection β h).map τ = movingDirection β (fun i => τ (h i)) := by
  unfold movingDirection
  rw [expandMatrixRing_map, fullDirectionMatrixRing_map]

theorem movingDirection_complex (h : (α → γ) → ℂ) :
    movingDirection β h =
      expandMatrix (fullSelectionIndices α (β × γ)) (fullDirectionMatrix β h) := rfl

theorem movingDirection_eval {V K : Type*} [CommRing K]
    (polyH : (α → γ) → MvPolynomial V K) (node : V → K) (τ : K →+* ℂ) :
    ((movingDirection β polyH).map (MvPolynomial.eval node)).map τ =
      expandMatrix (fullSelectionIndices α (β × γ))
        (fullDirectionMatrix β (fun i => τ (MvPolynomial.eval node (polyH i)))) := by
  rw [movingDirection_map, movingDirection_map, movingDirection_complex]

open NumberField in
theorem movingDirection_bounds {K I J : Type} [Field K] [NumberField K] [Fintype I] [Fintype J]
    (w : I → J → K) :
    ∃ den : ℕ, ∃ bound : ℝ, 0 < den ∧
      (∀ i j, (den : K) * w i j ∈ (integralClosure ℤ K).toSubring) ∧
      0 ≤ bound ∧ ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (w i j)‖ ≤ bound := by
  classical
  obtain ⟨a,ha,h⟩ := Q484.Criterion.common_denominator (fun t : I × J => w t.1 t.2)
  let D : Ideal (𝓞 K) := Ideal.span {a}
  have hD : D ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ha
  obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp
    (show (D.absNorm : 𝓞 K) ∈ Ideal.span {a} from Ideal.absNorm_mem D)
  have hm := congrArg (algebraMap (𝓞 K) K) hd
  rw [map_natCast, map_mul] at hm
  let g := fun t : (K →+* ℂ) × I × J => ‖t.1 (w t.2.1 t.2.2)‖
  refine ⟨D.absNorm, ∑ t, g t, Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hD),
    ?_, Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_⟩
  · intro i j
    obtain ⟨b,hb⟩ := h (i,j)
    change algebraMap (𝓞 K) K a * w i j = algebraMap (𝓞 K) K b at hb
    change IsIntegral ℤ ((D.absNorm : K) * w i j)
    rw [hm, mul_comm _ (algebraMap (𝓞 K) K d), mul_assoc, hb, ← map_mul]
    exact RingOfIntegers.isIntegral_coe _
  · intro ψ i j
    exact Finset.single_le_sum (f := g) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ (ψ,i,j))

end
end Q484.General
