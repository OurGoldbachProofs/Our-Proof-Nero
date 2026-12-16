import Q484.Signed.CMMarkPairAxis
import Q484.Signed.CMMarkPairTail
import Q484.Signed.CMMarkJetError
import Q484.Signed.CMMarkMixed
import Q484.Signed.CMMarkMixedTaylor
import Q484.Signed.CMMarkWeightedJet

namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal MvPolynomial NumberField

variable {I J F K : Type} [Field F] [NumberField F]
    [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {base N factor cut : ℕ} {A : ℝ}

theorem cm_mark_pair_analytic (ξ η : MarkIndex I J) (c : I → F) (σ : F →+* K)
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
      ∑ t ∈ L, σ (cmMarkMixedTaylor (cmMarkMixed b) w (∑ i, r i) t.1 t.2) *
        (x (.inl ξ)^t.1 * x (.inl η)^t.2) else 0
    let full := fun r : Fin m → ℕ => if ∀ i, i ≠ axis → r i = 0 then
      ∑' t : ℕ × ℕ, σ (cmMarkMixedTaylor (cmMarkMixed b) w (∑ i, r i) t.1 t.2) *
        (x (.inl ξ)^t.1 * x (.inl η)^t.2) else 0
    CMMarkWeighted c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut
      (fun t : ↥S => ∑ i, t.val i) 0 0 1 0 1 (A * (p : ℝ)) (cmJetMatrix S jet) ∧
    CMJetError (fun r : ↥S => ∑ j, r.val j) 1 (A * (p : ℝ)) ((1/2 : ℝ)^n)
      (cmJetMatrix S full) (cmJetMatrix S jet) := by
  intro jet full
  refine ⟨cm_mark_pair_axis p ξ η c σ x R b w L hd hy hf hR hξ hη hA hd' hw hs S axis hS, ?_⟩
  have e := cm_mark_mixed_bounds σ b hd hA hd'
  have h (r : Fin m → ℕ) :
      ‖full r‖ ≤ (A * (p : ℝ))^(∑ i, r i) ∧
      ‖jet r‖ ≤ (A * (p : ℝ))^(∑ i, r i) ∧
      ‖full r - jet r‖ ≤ (A * (p : ℝ))^(∑ i, r i) * (1/2 : ℝ)^n := by
    by_cases g : ∀ i, i ≠ axis → r i = 0
    · simp only [full, jet, ite_eq_left g]
      exact (cm_mark_pair_tail p ξ η σ x R (cmMarkMixed b) w (∑ i, r i) L n hL hR hξ hη
        hA (fun i j => (e i j).2) hw hs).2
    · simp only [full, jet, ite_eq_right g, sub_zero, norm_zero]
      exact ⟨by positivity, by positivity, by positivity⟩
  refine cm_mark_jet_error S hS full jet zero_le_one (by positivity) (by positivity) ?_ ?_ ?_
  · intro r _
    simpa only [one_mul] using (h r).1
  · intro r _
    simpa only [one_mul] using (h r).2.1
  · intro r _
    simpa only [one_mul] using (h r).2.2

end Q484.Signed
