import Q484.Smooth.GridDigitBound
import Q484.Smooth.GridStream
import Q484.Smooth.IdealNorm
import Q484.Smooth.WaveTransfer

namespace Q484.Upper
open Q484.Smooth
open scoped NumberField

/-- A single radix check suffices for the whole wave window. -/
theorem streamWindow {n s m k : ℕ} (x : ℝ)
    (h : 2^(s-1) * ⌊x^3/2⌋₊ < m^k)
    (t : Fin (n*s) × Bool) (u : ℤ)
    (hu : |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊) :
    u.natAbs < m^k := by
  have hbit : waveBit t < s :=
    ((finProdFinEquiv (m := n) (n := s)).symm t.1).2.isLt
  have hnat : u.natAbs ≤ 2^(waveBit t) * ⌊x^3/2⌋₊ := by
    have hcast : (u.natAbs : ℤ) ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ := by
      simpa using hu
    exact_mod_cast hcast
  exact lt_of_le_of_lt (hnat.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : waveBit t ≤ s-1)))) h

set_option maxHeartbeats 2000000 in
/-- Preserve the digit words produced by gridPhysicalStream. Only individual letters
need a common denominator and an archimedean bound. -/
theorem streamBounds {Ξ X K T : Type} [Field K] [NumberField K]
    [Fintype X] [DecidableEq X] {m k : ℕ} {ρ δ W : ℝ}
    (window : T → ℤ → Prop)
    (encode : T → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (Z : Ξ → Matrix X X K) (τ : K →+* ℂ) (ideal : T → ℤ → Matrix X X ℂ)
    (J : Ideal (𝓞 K)) (B : ℝ) (hJ : J ≠ ⊥) (hB : 0 ≤ B)
    (hz : ∀ t l, boundedLetter m l → ∀ i j, IdealClears J (Z (encode t l) i j))
    (hs : ∀ t l, boundedLetter m l → ∀ (σ : K →+* ℂ) i j, ‖σ (Z (encode t l) i j)‖ ≤ B)
    (hnorm : ((k * (3 * 2^k) : ℕ) : ℝ) * normalizedLogNorm J ≤ W * Real.log 2)
    (stream : ∃ digits : T → ℤ → List Ξ, ∃ E : T → ℤ → Matrix X X ℂ,
      (∀ t u, window t u → ((ideal t u - E t u).rank : ℝ) ≤ ρ) ∧
      (∀ t u, window t u → ∀ i j, ‖E t u i j - τ (((digits t u).map Z).prod i j)‖ ≤ δ) ∧
      (∀ t u, (digits t u).length ≤ k * (3 * 2^k)) ∧
      (∀ t u, ∀ a ∈ digits t u, ∃ l, boundedLetter m l ∧ encode t l = a) ∧
      (∀ t u, window t u → ∃ d : Fin k → ℤ,
        digits t u = (digitLetters m d).map (encode t))) :
    let n := k * (3 * 2^k)
    let B₀ := ((Fintype.card X : ℝ) * B + 1)^n
    ∃ digits : T → ℤ → List Ξ, ∃ E : T → ℤ → Matrix X X ℂ,
      (∀ t u, window t u → ((ideal t u - E t u).rank : ℝ) ≤ ρ) ∧
      (∀ t u, window t u → ∀ i j, ‖E t u i j - τ (((digits t u).map Z).prod i j)‖ ≤ δ) ∧
      (∀ t u, window t u → (digits t u).length ≤ n) ∧
      (∀ t u, window t u → ∀ i j, IdealClears (J^n) (((digits t u).map Z).prod i j)) ∧
      (∀ t u, window t u → ∀ (σ : K →+* ℂ) i j, ‖σ (((digits t u).map Z).prod i j)‖ ≤ B₀) ∧
      J^n ≠ ⊥ ∧ 1 ≤ B₀ ∧ normalizedLogNorm (J^n) ≤ W * Real.log 2 ∧
      (∀ t u, ∀ a ∈ digits t u, ∃ l, boundedLetter m l ∧ encode t l = a) ∧
      (∀ t u, window t u → ∃ d : Fin k → ℤ,
        digits t u = (digitLetters m d).map (encode t)) := by
  intro n B₀
  obtain ⟨digits,E,hE,he,hl,ha,hex⟩ := stream
  have hlen : ∀ t u, window t u → (digits t u).length ≤ n := fun t u _ => hl t u
  have den : ∀ t u, window t u → ∀ a ∈ digits t u, ∀ i j, IdealClears J (Z a i j) := by
    intro t u _ a ha'
    obtain ⟨l,hl',rfl⟩ := ha t u a ha'
    exact hz t l hl'
  have arch : ∀ t u, window t u → ∀ a ∈ digits t u, ∀ (σ : K →+* ℂ) i j,
      ‖σ (Z a i j)‖ ≤ B := by
    intro t u _ a ha'
    obtain ⟨l,hl',rfl⟩ := ha t u a ha'
    exact hs t l hl'
  have both := gridDigitBound window digits Z hlen den hB arch
  have hbase : 1 ≤ (Fintype.card X : ℝ) * B + 1 := le_add_of_nonneg_left (by positivity)
  refine ⟨digits,E,hE,he,hlen,fun t u h => (both t u h).1,fun t u h => (both t u h).2,
    pow_ne_zero n hJ,one_le_pow₀ hbase,?_,ha,hex⟩
  unfold normalizedLogNorm
  rw [map_pow, Nat.cast_pow, Real.log_pow, mul_div_assoc]
  exact hnorm

end Q484.Upper
