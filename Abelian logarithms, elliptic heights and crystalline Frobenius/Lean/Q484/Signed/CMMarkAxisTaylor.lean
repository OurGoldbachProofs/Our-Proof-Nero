import Q484.Signed.CMMarkWeightedJet
import Q484.Signed.CMMarkTaylorShift

namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal MvPolynomial NumberField

variable {I J F K : Type} [Field F] [NumberField F]
    [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {base N factor cut r : ℕ} {A B : ℝ}

theorem cm_mark_axis_taylor (ξ : MarkIndex I J) (c : I → F) (σ : F →+* K)
    (x : MarkParam I J → K) (R : MarkParam I J → ℝ)
    (d : ℕ → F) (y : F) (L : ℕ)
    (hd : ∀ n, ∃ z : 𝓞 F, ((base^(n+r) : ℕ) : F) * d n = algebraMap (𝓞 F) F z)
    (hy : ∃ z : 𝓞 F, (N : F) * y = algebraMap (𝓞 F) F z)
    (hf : 1 ≤ factor) (hR : ∀ i, 0 ≤ R i)
    (hξ : ‖x (.inl ξ)‖ ≤ R (.inl ξ) * (1/2))
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hd' : ∀ n, ‖σ (d n)‖ ≤ A * B^n)
    (hy' : ‖σ y‖ * B * (p : ℝ) * R (.inl ξ) ≤ 1)
    {m : ℕ} (S : Finset (Fin m → ℕ)) (axis : Fin m)
    (hS : ∀ i ∈ S, ∀ t, t ≤ i → t ∈ S) :
    let jet := fun t : Fin m → ℕ => if ∀ i, i ≠ axis → t i = 0 then
      ∑ j : Fin (L+1), σ (cmMarkTaylorCoeff d y (∑ i, t i) j.val) * x (.inl ξ)^j.val
      else 0
    CMMarkWeighted c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut
      (fun t : ↥S => ∑ i, t.val i) r 0 A 0 1 (B * (p : ℝ)) (cmJetMatrix S jet) := by
  intro jet
  refine cm_mark_weighted_jet S hS jet hA (by positivity) ?_
  intro t _
  simp only [zero_mul, Nat.add_zero, one_mul, Nat.zero_add]
  by_cases h : ∀ i, i ≠ axis → t i = 0
  · simpa only [jet, ite_eq_left h] using
      cm_mark_taylor_shift (cut := cut) p ξ c σ x R d y (∑ i, t i) L
        hd hy hf hR hξ hA hB hd' hy'
  · simp only [jet, ite_eq_right h]
    exact cm_mark_zero_entry (by positivity)

end Q484.Signed
