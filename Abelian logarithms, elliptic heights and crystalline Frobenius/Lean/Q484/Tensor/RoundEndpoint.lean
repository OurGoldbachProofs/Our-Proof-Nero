import Q484.Tensor.RoundedWords
import Q484.Smooth.EntryRound

namespace Q484.Tensor
open scoped NumberField
open Q484.Smooth

variable {F I J W V : Type*} [Field F] [NumberField F]

theorem endpointMultiple {x : F} {b : ℕ}
    (h : IdealClears (Ideal.span {(b : 𝓞 F)}) x) (d : ℕ) :
    IdealClears (Ideal.span {((d*b : ℕ) : 𝓞 F)}) x := by
  intro a ha
  apply h
  rw [Ideal.mem_span_singleton] at ha ⊢
  exact dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_left _ _) ha

/-- A single rounding on a disjoint union handles the weights, constant
matrix and rectangular terminal letters, even for empty index sets. -/
theorem roundEndpoint (τ : F →+* ℂ) (i₀ : F) (hi : τ i₀ = Complex.I)
    (bits r : ℕ) (ae : Finset W)
    (w : W → ℂ) (C : Matrix I J ℂ) (A : W → Matrix I J ℂ)
    (K : V → Type*) [∀ v, NormedField (K v)] [∀ v, IsUltrametricDist (K v)]
    (σ : ∀ v, F →+* K v) (M : V → ℝ) (hM : ∀ v, 1 ≤ M v)
    (hb : ∀ v, (‖σ v (2 : F)‖⁻¹)^bits ≤ M v) :
    ∃ (we : W → F) (ce : Matrix I J F) (E : W → Matrix I J F),
      (∀ d : ℕ, let D := Ideal.span {((d * 2^bits : ℕ) : 𝓞 F)};
                (∀ k, IdealClears D (we k)) ∧
                (∀ i j, IdealClears D (ce i j)) ∧
                (∀ k i j, IdealClears D (E k i j))) ∧
      (∀ k, ‖w k - τ (we k)‖ ≤ 2 / (2 : ℝ)^bits) ∧
      (∀ i j, ‖C i j - τ (ce i j)‖ ≤ 2 / (2 : ℝ)^bits) ∧
      (∀ k i j, ‖A k i j - τ (E k i j)‖ ≤ 2 / (2 : ℝ)^bits) ∧
      (∀ v k, k ∈ ae → ‖σ v (we k)‖ ≤ M v) ∧
      (∀ v i j, ‖σ v (ce i j)‖ ≤ M v * M v ^ (r+1)) ∧
      (∀ v k, k ∈ ae → ∀ i j, ‖σ v (E k i j)‖ ≤ M v) := by
  let z : W ⊕ ((I × J) ⊕ (W × I × J)) → ℂ :=
    Sum.elim w (Sum.elim (fun p => C p.1 p.2) (fun p => A p.1 p.2.1 p.2.2))
  obtain ⟨f, D, rfl, _, _, hf⟩ := gaussianDyadicRoundIdeal τ i₀ hi bits z
  have bound (v : V) (a : W ⊕ ((I × J) ⊕ (W × I × J))) : ‖σ v (f a)‖ ≤ M v :=
    rounded_scalar (σ v) (rounded_integral (σ v)) (rounded_denominator (σ v) bits (hb v))
      (hf a).1
  refine ⟨fun k => f (.inl k), Matrix.of fun i j => f (.inr (.inl (i,j))),
    fun k => Matrix.of fun i j => f (.inr (.inr (k,i,j))), ?_,
    fun k => (hf (.inl k)).2, fun i j => (hf (.inr (.inl (i,j)))).2,
    fun k i j => (hf (.inr (.inr (k,i,j)))).2, fun v k _ => bound v (.inl k),
    ?_, fun v k _ i j => bound v (.inr (.inr (k,i,j)))⟩
  · intro d
    exact ⟨fun k => endpointMultiple (hf (.inl k)).1 d,
      fun i j => endpointMultiple (hf (.inr (.inl (i,j)))).1 d,
      fun k i j => endpointMultiple (hf (.inr (.inr (k,i,j)))).1 d⟩
  · intro v i j
    exact (bound v (.inr (.inl (i,j)))).trans
      (le_mul_of_one_le_right (zero_le_one.trans (hM v)) (one_le_pow₀ (hM v)))

end Q484.Tensor

