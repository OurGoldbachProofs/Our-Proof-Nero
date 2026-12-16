import Q484.Signed.CMMarkXiOrigin
import Q484.Signed.CMMarkXiPositive
import Q484.Signed.CMMarkInverseWeight
import Q484.Signed.CMMarkScalarProduct
import Q484.Signed.CMMarkTaylorShift

namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal MvPolynomial NumberField

variable {I J F K : Type} [Field F] [NumberField F]
    [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {base N factor cut den : ℕ} {A B : ℝ}

theorem cm_mark_xi_axis (i : I) (ξ : MarkIndex I J) (c : I → F) (σ : F →+* K)
    (x : MarkParam I J → K) (R : MarkParam I J → ℝ)
    (d : ℕ → F) (y : F) (L : ℕ)
    (hd : ∀ n, ∃ z : 𝓞 F, ((base^(n+1) : ℕ) : F) * d n = algebraMap (𝓞 F) F z)
    (hy : ∃ z : 𝓞 F, (N : F) * y = algebraMap (𝓞 F) F z)
    (hf : 1 ≤ factor) (hR : ∀ i, 0 ≤ R i)
    (hξ : ‖x (.inl ξ)‖ ≤ R (.inl ξ) * (1/2))
    (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hd' : ∀ n, ‖σ (d n)‖ ≤ A * B^n)
    (hy' : ‖σ y‖ * B * (p : ℝ) * R (.inl ξ) ≤ 1)
    (hc : ∃ z : 𝓞 F, (den : F) * c i = algebraMap (𝓞 F) F z)
    (hne : σ (c i) ≠ 0) (hsmall : ‖σ (c i)‖ ≤ R (.inr i) * (1/2))
    (hsize : R (.inr i) * A ≤ 1)
    (hW : 1 ≤ A * (B * (p : ℝ)))
    {m n : ℕ} (axis : Fin m) (S : Finset (Fin m → ℕ))
    (hS : ∀ j ∈ S, ∀ t, t ≤ j → t ∈ S) (hn : ∀ t ∈ S, (∑ j, t j) ≤ n) :
    let a := fun t : Fin m → ℕ => if t = 0 then
      (∑ j : Fin (L+1), σ (cmMarkTaylorCoeff d y 0 j.val) * x (.inl ξ)^j.val) - (σ (c i))⁻¹
      else if ∀ j, j ≠ axis → t j = 0 then
        ∑ j : Fin (L+1), σ (cmMarkTaylorCoeff d y (∑ k, t k) j.val) * x (.inl ξ)^j.val
      else 0
    CMMarkWeighted c ((eval x).comp (MvPolynomial.map σ)) R (base*den) N factor cut
      (fun t : ↥S => ∑ j, t.val j) 0 0 1 1 1 (A * (B * (p : ℝ))) (cmJetMatrix S a)⁻¹ := by
  intro a
  letI : Nonempty (MarkParam I J) := ⟨.inr i⟩
  obtain ⟨hz, h0⟩ := cm_mark_xi_origin (cut := cut) p i ξ c σ x R d y L hd hy hf
    hR hξ hA hB hd' hy' hc hne hsmall hsize
  have he : a 0 = (∑ j : Fin (L+1), σ (cmMarkTaylorCoeff d y 0 j.val) * x (.inl ξ)^j.val) -
      (σ (c i))⁻¹ := if_pos rfl
  rw [← he] at hz h0
  refine cm_mark_inverse_weight S hS a n hn hz zero_le_one hW hR h0 ?_
  have hd₂ (k : ℕ) : ∃ z : 𝓞 F, (((base*den)^(k+1) : ℕ) : F) * d k = algebraMap (𝓞 F) F z := by
    obtain ⟨z, e⟩ := hd k
    refine ⟨(den : 𝓞 F)^(k+1) * z, ?_⟩
    rw [map_mul, map_pow, map_natCast, ← e, mul_pow, Nat.cast_mul]
    simp only [Nat.cast_pow]
    ring
  intro t _ ht
  apply cmMarkScalarProduct h0 _ hR (pow_nonneg (zero_le_one.trans hW) _)
  simp only [a, if_neg ht]
  exact cm_mark_xi_positive p ξ c σ x R d y L hd₂ hy hf hR hξ hA hB hd' hy' axis t ht

end Q484.Signed
