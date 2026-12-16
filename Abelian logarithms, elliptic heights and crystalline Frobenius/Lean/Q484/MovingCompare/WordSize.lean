import Q484.Smooth.WordLocal
import Q484.Smooth.IdealNorm
import Q484.Smooth.WaveTransfer

namespace Q484.MovingCompare
open Q484.Smooth
open scoped NumberField

variable {K X Ξ : Type} [Field K] [NumberField K] [Fintype X] [DecidableEq X]
    {n l : ℕ}

structure WordSize (x : ℝ) (Z : Ξ → Matrix X X K)
    (digits : Fin (n*l) × Bool → ℤ → List Ξ) (W B : ℝ) where
  J : Ideal (𝓞 K)
  hJ : J ≠ ⊥
  length : ℕ
  size : ℝ
  hsize : 0 ≤ size
  hlen : ∀ a j, |j| ≤ (2 : ℤ)^(waveBit a) * ⌊x^3/2⌋₊ → (digits a j).length ≤ length
  hden : ∀ a j, |j| ≤ (2 : ℤ)^(waveBit a) * ⌊x^3/2⌋₊ →
    ∀ z ∈ digits a j, ∀ i k, IdealClears J (Z z i k)
  hall : ∀ a j, |j| ≤ (2 : ℤ)^(waveBit a) * ⌊x^3/2⌋₊ →
    ∀ z ∈ digits a j, ∀ (σ : K →+* ℂ) i k, ‖σ (Z z i k)‖ ≤ size
  hB : ((Fintype.card X : ℝ) * size + 1)^length ≤ B
  hJlog : (length : ℝ) * normalizedLogNorm J ≤ W * Real.log 2

variable {x W B : ℝ} {Z : Ξ → Matrix X X K}
    {digits : Fin (n*l) × Bool → ℤ → List Ξ}

omit [DecidableEq X] in
theorem WordSize.nonneg (v : WordSize x Z digits W B) : 0 ≤ B := by
  have h := v.hsize
  exact le_trans (by positivity) v.hB

theorem WordSize.bounds (v : WordSize x Z digits W B) :
    ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧
      (∀ a j, |j| ≤ (2 : ℤ)^(waveBit a) * ⌊x^3/2⌋₊ →
        ∀ i k, IdealClears J (((digits a j).map Z).prod i k)) ∧
      (∀ a j, |j| ≤ (2 : ℤ)^(waveBit a) * ⌊x^3/2⌋₊ →
        ∀ (σ : K →+* ℂ) i k, ‖σ (((digits a j).map Z).prod i k)‖ ≤ B) ∧
      normalizedLogNorm J ≤ W * Real.log 2 := by
  have h (a : Fin (n*l) × Bool) (j : ℤ)
      (hj : |j| ≤ (2 : ℤ)^(waveBit a) * ⌊x^3/2⌋₊) :=
    wordLocal Z (digits a j) (v.hlen a j hj) (v.hden a j hj) v.hsize (v.hall a j hj)
  refine ⟨v.J ^ v.length, ?_, fun a j hj => (h a j hj).1,
    fun a j hj σ i k => ((h a j hj).2 σ i k).trans v.hB, ?_⟩
  · change v.J ^ v.length ≠ 0
    exact pow_ne_zero _ v.hJ
  · unfold normalizedLogNorm
    rw [map_pow, Nat.cast_pow, Real.log_pow, mul_div_assoc]
    exact v.hJlog

end Q484.MovingCompare
