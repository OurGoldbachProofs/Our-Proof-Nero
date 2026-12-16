import Mathlib

namespace Q484.Spectral

noncomputable section
open scoped Classical

variable {S J : Type*} [Fintype S] [Fintype J]
  {d : S → Type*} [∀ i, Fintype (d i)]

/-- All sites use separate blocks, as in ATG Theorem 1.1. -/
def blockTensor (T : J → (∀ i, d i) → ℂ) (y : ∀ i, J × d i) : ℂ :=
  ∑ j, if ∀ i, (y i).1 = j then T j (fun i => (y i).2) else 0

/-- Coefficient formula for restriction by a matrix on each site. -/
def contractSites {e : S → Type*} [∀ i, Fintype (e i)]
    (A : ∀ i, Matrix (d i) (e i) ℂ) (T : (∀ i, e i) → ℂ)
    (x : ∀ i, d i) : ℂ :=
  ∑ y : ∀ i, e i, (∏ i, A i (x i) (y i)) * T y

def foldBlocks (J : Type*) (d : S → Type*) (i : S) : Matrix (d i) (J × d i) ℂ :=
  fun x y => if x = y.2 then 1 else 0

theorem contract_blockTensor (T : J → (∀ i, d i) → ℂ) :
    contractSites (foldBlocks J d) (blockTensor T) = ∑ j, T j := by
  funext x
  simp only [contractSites, blockTensor, Finset.mul_sum, Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (fun i => (j, x i))]
  · simp [foldBlocks]
  · intro y _ hy
    by_cases h : ∀ i, (y i).1 = j
    · have hn : ¬ ∀ i, x i = (y i).2 := by
        intro heq
        apply hy
        funext i
        exact Prod.ext (h i) (heq i).symm
      obtain ⟨i, hi⟩ := not_forall.mp hn
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [foldBlocks, hi]), zero_mul]
    · simp [h]
  · simp

/-- Only restriction monotonicity and direct-sum additivity of the
ordinary ATG spectral functional at one fixed placement are needed. -/
theorem spectral_sum_le (T : J → (∀ i, d i) → ℂ)
    (φ : ((∀ i, d i) → ℂ) → ℝ)
    (ψ : ((∀ i, J × d i) → ℂ) → ℝ)
    (mono : ∀ (A : ∀ i, Matrix (d i) (J × d i) ℂ) V,
      φ (contractSites A V) ≤ ψ V)
    (add : ∀ U, ψ (blockTensor U) = ∑ j, φ (U j)) :
    φ (∑ j, T j) ≤ ∑ j, φ (T j) := by
  rw [← contract_blockTensor T, ← add T]
  exact mono _ _

end
end Q484.Spectral
