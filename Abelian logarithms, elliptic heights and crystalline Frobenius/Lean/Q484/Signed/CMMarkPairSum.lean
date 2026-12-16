import Q484.Signed.CMMarkPair
import Q484.Signed.CMMarkMixedTaylor
import Q484.Signed.CMMarkWeightedJet

namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal MvPolynomial NumberField

variable {I J F K : Type} [Field F] [NumberField F]
    [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {base N factor cut : ℕ} {A : ℝ}

theorem cm_mark_pair_sum (ξ η : MarkIndex I J) (c : I → F) (σ : F →+* K)
    (x : MarkParam I J → K) (R : MarkParam I J → ℝ)
    (U : ℕ → ℕ → F) (w : F) (k : ℕ) (L : Finset (ℕ × ℕ))
    (hd : ∀ m n, ∃ z : 𝓞 F, ((base^(m+n) : ℕ) : F) * U m n = algebraMap (𝓞 F) F z)
    (hy : ∃ z : 𝓞 F, (N : F) * w = algebraMap (𝓞 F) F z)
    (hf : 1 ≤ factor) (hR : ∀ i, 0 ≤ R i)
    (hξ : ‖x (.inl ξ)‖ ≤ R (.inl ξ) * (1/2))
    (hη : ‖x (.inl η)‖ ≤ R (.inl η) * (1/2))
    (hA : 0 ≤ A) (hd' : ∀ m n, ‖σ (U m n)‖ ≤ A^(m+n))
    (hw : ‖σ w‖ * A * (p : ℝ) * R (.inl ξ) ≤ 1) (hs : A * (p : ℝ) * R (.inl η) ≤ 1) :
    MatrixExpansion c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut 0 k
      ((A * (p : ℝ))^k) (Matrix.of fun (_ _ : Unit) =>
        ∑ t ∈ L, σ (cmMarkMixedTaylor U w k t.1 t.2) * (x (.inl ξ)^t.1 * x (.inl η)^t.2)) := by
  let M := fun t : ℕ × ℕ => Matrix.of fun (_ _ : Unit) =>
    σ (cmMarkMixedTaylor U w k t.1 t.2) * (x (.inl ξ)^t.1 * x (.inl η)^t.2)
  have he : (Matrix.of fun (_ _ : Unit) =>
        ∑ t ∈ L, σ (cmMarkMixedTaylor U w k t.1 t.2) * (x (.inl ξ)^t.1 * x (.inl η)^t.2)) =
      ∑ t ∈ L, M t := by
    ext i j : 1
    simp only [Matrix.sum_apply, M, Matrix.of_apply]
  rw [he]
  refine MatrixExpansion.sum L (fun t => ?_) (by positivity)
  refine MatrixExpansion.cmPair ξ η t.1 t.2 (cmMarkMixedTaylor U w k t.1 t.2)
    c σ x R _ ?_ hf hR hξ hη
    (cm_mark_mixed_taylor_norm p σ U w k t.1 t.2 hA (hR _) (hR _) hd' hw hs)
  rw [show base^(t.1+t.2+k) * (t.1+t.2).factorial * k.factorial * N^(t.1+t.2) =
    base^(t.1+t.2+k) * N^(t.1+t.2) * (t.1+t.2).factorial * k.factorial by ac_rfl]
  exact cm_mark_mixed_taylor_integral U w k t.1 t.2 hd hy

end Q484.Signed
