import Q484.Signed.CMMarkXiScalar
import Q484.Signed.CMMarkInverseEntries

namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal MvPolynomial NumberField
open scoped Classical

variable {K : Type} [NormedField K] [IsUltrametricDist K] {L : ℕ}
variable {F I J : Type} [Field F] [NumberField F] [CompleteSpace K]
    {base N u v u' v' : ℕ}

theorem cm_xi_inverse_jet (i : I) (ξ : MarkIndex I J) (a : Fin (L+1) → F)
    (c : I → F) (σ : F →+* K) (x : MarkParam I J → K) (R : MarkParam I J → ℝ)
    (hx : ∀ j, ∃ z : 𝓞 F,
      ((base^(j.val+u) * j.val.factorial * N^(j.val+v) : ℕ) : F) * a j = algebraMap (𝓞 F) F z)
    (hc : ∃ z : 𝓞 F, ((base^u' * N^v' : ℕ) : F) * c i = algebraMap (𝓞 F) F z)
    (hu : u+u' ≤ 1) (hv : v+v' ≤ 1) (factor cut : ℕ) (hf : 1 ≤ factor)
    (hR : ∀ j, 0 ≤ R j)
    (hξ : ‖x (.inl ξ)‖ ≤ R (.inl ξ) * (1/2))
    (ha : ∀ j, ‖σ (a j)‖ * (R (.inr i) * R (.inl ξ)^j.val) ≤ 1)
    (hne : σ (c i) ≠ 0) (hsmall : ‖σ (c i)‖ ≤ R (.inr i) * (1/2))
    (hB : R (.inr i) ≤ 1)
    {d n deg cost : ℕ} {B : ℝ} (S : Finset (Fin d → ℕ))
    (hS : ∀ k ∈ S, ∀ t, t ≤ k → t ∈ S) (hn : ∀ r ∈ S, (∑ k, r k) ≤ n)
    (b : (Fin d → ℕ) → K) (hb : 1 ≤ B)
    (hz : b 0 = (∑ j, σ (a j) * x (.inl ξ)^j.val) - (σ (c i))⁻¹)
    (h : ∀ t ∈ S, t ≠ 0 → MatrixExpansion c ((eval x).comp (MvPolynomial.map σ)) R
      base N factor cut (deg * ∑ k, t k) (cost * ∑ k, t k) (B^(∑ k, t k))
      (Matrix.of fun (_ _ : Unit) => b t)) :
    MatrixExpansion c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut
      (deg*n) (cost*n) (B^n) (cmJetMatrix S b)⁻¹ := by
  letI : Nonempty (MarkParam I J) := ⟨.inr i⟩
  obtain ⟨hz',h0⟩ := cm_xi_scalar i ξ a c σ x R hx hc hu hv factor cut hf hR hξ ha hne hsmall hB
  refine cm_mark_inverse_of_entries S hS b n hn ?_ hb hR ?_ h
  · rw [hz]
    exact hz'
  · rw [hz]
    exact h0

end Q484.Signed
