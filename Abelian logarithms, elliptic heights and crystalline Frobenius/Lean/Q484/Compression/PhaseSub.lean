import Q484.Compression.Phase
import Q484.Compression.Substitution

noncomputable section
namespace Q484.Compression
open MvPolynomial
variable {σ τ υ ι : Type*} [Fintype τ] [Fintype υ]

def rowForm (E : Matrix σ τ ℂ) (i : σ) : MvPolynomial τ ℂ :=
  ∑ j, C (E i j) * X j

theorem rowForm_mul (A : Matrix σ υ ℂ) (E : Matrix υ τ ℂ) (i : σ) :
    rowForm (A * E) i = ∑ j, C (A i j) * rowForm E j := by
  simp only [rowForm, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem rowForm_sub (E : Matrix σ τ ℂ) (B : Matrix τ τ ℂ) (i : σ) :
    aeval (linearFormSub B) (rowForm E i) = rowForm (E * B) i := by
  rw [rowForm_mul]
  simp only [rowForm, map_sum, map_mul, aeval_C, aeval_X, linearFormSub]
  rfl

variable [DecidableEq ι] (S : Finset (Finset ι))
    (E : Matrix ↥S τ ℂ) (B : Matrix τ τ ℂ) (ρ Δ : ι → ℂ)

theorem phase_substitution (hS : ∀ c ∈ S, ∀ q ⊆ c, q ∈ S)
    (he : cornerDownMatrix S ρ * E = E * B) :
    aeval (linearFormSub B) (phase S (rowForm E) Δ) =
      phase S (rowForm E) (ρ + Δ) := by
  rw [phase_add S _ ρ Δ hS]
  simp only [phase, map_sum, map_mul, aeval_C, rowForm_sub, ← he, rowForm_mul]
  rfl

def phaseCoupling (n : ℕ) (w : ℕ → ℂ) (v : MvPolynomial τ ℂ) :=
  ∑ k ∈ Finset.range n, C (w k) * v ^ k

theorem phaseCoupling_substitution (hS : ∀ c ∈ S, ∀ q ⊆ c, q ∈ S)
    (he : cornerDownMatrix S ρ * E = E * B) (n : ℕ) (w : ℕ → ℂ) :
    aeval (linearFormSub B) (phaseCoupling n w (phase S (rowForm E) Δ)) =
      phaseCoupling n w (phase S (rowForm E) (ρ + Δ)) := by
  simp only [phaseCoupling, map_sum, map_mul, map_pow, aeval_C,
    phase_substitution S E B ρ Δ hS he]
  rfl

end Q484.Compression

