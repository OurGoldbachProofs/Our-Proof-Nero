import Q484.Signed.CMMarkTaylor
import Q484.Signed.CMMarkTaylorCoefficients

namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal MvPolynomial NumberField

variable {I J F K : Type} [Field F] [NumberField F]
    [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {base N factor cut r : ℕ} {A B : ℝ}

theorem cm_mark_taylor_shift (ξ : MarkIndex I J) (c : I → F) (σ : F →+* K)
    (x : MarkParam I J → K) (R : MarkParam I J → ℝ)
    (d : ℕ → F) (y : F) (k L : ℕ)
    (hd : ∀ n, ∃ z : 𝓞 F, ((base^(n+r) : ℕ) : F) * d n = algebraMap (𝓞 F) F z)
    (hy : ∃ z : 𝓞 F, (N : F) * y = algebraMap (𝓞 F) F z)
    (hf : 1 ≤ factor) (hR : ∀ i, 0 ≤ R i)
    (hξ : ‖x (.inl ξ)‖ ≤ R (.inl ξ) * (1/2))
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hd' : ∀ n, ‖σ (d n)‖ ≤ A * B^n)
    (hy' : ‖σ y‖ * B * (p : ℝ) * R (.inl ξ) ≤ 1) :
    MatrixExpansion c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut r k
      (A * (B * (p : ℝ))^k) (Matrix.of fun (_ _ : Unit) =>
        ∑ i : Fin (L+1), σ (cmMarkTaylorCoeff d y k i.val) * x (.inl ξ)^i.val) := by
  exact MatrixExpansion.cmTaylor (u := k+r) (v := 0) (k := k) ξ
    (fun i : Fin (L+1) => cmMarkTaylorCoeff d y k i.val) c σ x R _
    (fun i => cm_mark_taylor_integral d y k i.val hd hy)
    (by omega) (Nat.zero_le _) le_rfl hf hR hξ
    (fun i => cm_mark_taylor_norm p σ d y k i.val hA hB (hR _) hd' hy')

end Q484.Signed
