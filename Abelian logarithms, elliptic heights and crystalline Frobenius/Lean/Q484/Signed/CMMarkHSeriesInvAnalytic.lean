import Q484.Signed.CMMarkHSeriesAnalytic
namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal MvPolynomial NumberField

variable {I J F K : Type} [Field F] [NumberField F]
    [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {base N factor cut : ℕ} {A : ℝ}

theorem cm_mark_h_series_inv_analytic (ξ η : MarkIndex I J) (c : I → F) (σ : F →+* K)
    (x : MarkParam I J → K) (R : MarkParam I J → ℝ)
    (b : ℕ → F) (w : F) (L : Finset (ℕ × ℕ))
    (hd : ∀ j, ∃ z : 𝓞 F, ((base^(j+1) : ℕ) : F) * b j = algebraMap (𝓞 F) F z)
    (hy : ∃ z : 𝓞 F, (N : F) * w = algebraMap (𝓞 F) F z)
    (hf : 1 ≤ factor) (hR : ∀ i, 0 ≤ R i)
    (hξ : ‖x (.inl ξ)‖ ≤ R (.inl ξ) * (1/2))
    (hη : ‖x (.inl η)‖ ≤ R (.inl η) * (1/2))
    (hA : 0 ≤ A) (hd' : ∀ j, ‖σ (b j)‖ ≤ A^(j+1))
    (hw : ‖σ w‖ * A * (p : ℝ) * R (.inl ξ) ≤ 1) (hs : A * (p : ℝ) * R (.inl η) ≤ 1)
    (n : ℕ) (hL : ∀ t ∉ L, n ≤ t.1+t.2)
    {m : ℕ} (S : Finset (Fin m → ℕ)) (axis : Fin m)
    (hS : ∀ i ∈ S, ∀ t, t ≤ i → t ∈ S) :
    let jet := fun r : Fin m → ℕ => if ∀ i, i ≠ axis → r i = 0 then
      ∑ t ∈ L, σ (((t.1 + ∑ i, r i).choose t.1 : F) *
        PowerSeries.coeff (t.1 + ∑ i, r i) (PowerSeries.coeff t.2 (cmMarkHSeries (bSeries (-b)))) * w^t.1) *
        (x (.inl ξ)^t.1 * x (.inl η)^t.2) else 0
    let full := fun r : Fin m → ℕ => if ∀ i, i ≠ axis → r i = 0 then
      ∑' t : ℕ × ℕ, σ (((t.1 + ∑ i, r i).choose t.1 : F) *
        PowerSeries.coeff (t.1 + ∑ i, r i) (PowerSeries.coeff t.2 (cmMarkHSeries (bSeries (-b)))) * w^t.1) *
        (x (.inl ξ)^t.1 * x (.inl η)^t.2) else 0
    CMMarkWeighted c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut
      (fun t : ↥S => ∑ i, t.val i) 0 0 1 0 1 (A * (p : ℝ)) (cmJetMatrix S jet) ∧
    CMJetError (fun r : ↥S => ∑ j, r.val j) 1 (A * (p : ℝ)) ((1/2 : ℝ)^n)
      (cmJetMatrix S full) (cmJetMatrix S jet) := by
  have hdneg (j : ℕ) : ∃ z : 𝓞 F,
      ((base^(j+1) : ℕ) : F) * (-b) j = algebraMap (𝓞 F) F z := by
    obtain ⟨a,ha⟩ := hd j
    exact ⟨-a, by rw [Pi.neg_apply, mul_neg, ha, map_neg]⟩
  exact cm_mark_h_series_analytic p ξ η c σ x R (-b) w L hdneg hy hf hR hξ hη hA
    (fun j => by simpa only [Pi.neg_apply, map_neg, norm_neg] using hd' j)
    hw hs n hL S axis hS

end Q484.Signed
