import Q484.Signed.CMMarkXiCombined
import Q484.Signed.CMMarkXiScalar
import Q484.Signed.CMMarkTaylorShift

namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal MvPolynomial NumberField

variable {I J F K : Type} [Field F] [NumberField F]
    [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {base N factor cut den : ℕ} {A B : ℝ}

theorem cm_mark_xi_origin (i : I) (ξ : MarkIndex I J) (c : I → F) (σ : F →+* K)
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
    (hsize : R (.inr i) * A ≤ 1) :
    let z := (∑ j : Fin (L+1), σ (cmMarkTaylorCoeff d y 0 j.val) * x (.inl ξ)^j.val) -
      (σ (c i))⁻¹
    z ≠ 0 ∧ MatrixExpansion c ((eval x).comp (MvPolynomial.map σ)) R (base*den) N
      factor cut 0 0 1 (Matrix.of fun (_ _ : Unit) => z⁻¹) := by
  let a := fun j : Fin (L+1) => cmMarkTaylorCoeff d y 0 j.val
  have ha (j : Fin (L+1)) : ‖σ (a j)‖ * (R (.inr i) * R (.inl ξ)^j.val) ≤ 1 := by
    have h := cm_mark_taylor_norm p σ d y 0 j.val (zero_le_one.trans hA) hB (hR _) hd' hy'
    rw [pow_zero, mul_one] at h
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left h (hR _)).trans hsize
  have hu : R (.inr i) ≤ 1 :=
    (le_mul_of_one_le_right (hR _) hA).trans hsize
  refine ⟨cm_xi_nonzero (fun j => σ (a j)) _ _ (hR _) (hR _) hξ hsmall hne ha, ?_⟩
  refine MatrixExpansion.xiInverseCombined (base₁ := base) (base₂ := den)
    (fun _ _ : Unit => i) (fun _ _ => ξ) (fun _ _ => a) c σ x R 1 ?_ (fun _ _ => hc)
    factor cut hf hR (fun _ _ => hξ) (fun _ _ => ha) (fun _ _ => hne)
    (fun _ _ => hsmall) (fun _ _ => hu)
  intro _ _ j
  simpa only [Nat.factorial_zero, mul_one, Nat.zero_add] using
    cm_mark_taylor_integral d y 0 j.val hd hy

end Q484.Signed
