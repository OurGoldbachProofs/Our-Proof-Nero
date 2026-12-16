import Q484.Signed.CMMarkXiAxis
import Q484.Signed.CMMarkTaylorMatrix
import Q484.Signed.CMMarkShiftInverseError

namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal MvPolynomial NumberField

variable {I J F K : Type} [Field F] [NumberField F]
    [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {base N factor cut den : ℕ} {A B : ℝ}

theorem cm_jet_sub_scalar {m : ℕ} (S : Finset (Fin m → ℕ)) (a : (Fin m → ℕ) → K)
    (z : K) :
    cmJetMatrix S a - z • (1 : Matrix ↥S ↥S K) =
      cmJetMatrix S (fun t => if t = 0 then a 0 - z else a t) := by
  ext r s
  by_cases h : r = s
  · subst s
    simp [cmJetMatrix]
  by_cases le : s.val ≤ r.val
  · have hne : r.val - s.val ≠ 0 := fun e => h (Subtype.ext (le_antisymm (tsub_eq_zero_iff_le.mp e) le))
    simp only [cmJetMatrix, Matrix.of_apply, ite_eq_left le, ite_eq_right hne,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ite_eq_right h, smul_zero, sub_zero]
  · simp only [cmJetMatrix, Matrix.of_apply, ite_eq_right le,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ite_eq_right h, smul_zero, sub_zero]

theorem cm_mark_xi_analytic (i : I) (ξ : MarkIndex I J) (c : I → F) (σ : F →+* K)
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
    let a := fun t : Fin m → ℕ => if ∀ j, j ≠ axis → t j = 0 then
      ∑' h : ℕ, σ (cmMarkTaylorCoeff d y (∑ k, t k) h) * x (.inl ξ)^h else 0
    let b := fun t : Fin m → ℕ => if ∀ j, j ≠ axis → t j = 0 then
      ∑ j : Fin (L+1), σ (cmMarkTaylorCoeff d y (∑ k, t k) j.val) * x (.inl ξ)^j.val else 0
    let Z := (σ (c i))⁻¹ • (1 : Matrix ↥S ↥S K)
    CMMarkWeighted c ((eval x).comp (MvPolynomial.map σ)) R (base*den) N factor cut
      (fun t : ↥S => ∑ j, t.val j) 0 0 1 1 1 (A * (B * (p : ℝ))) (cmJetMatrix S b - Z)⁻¹ ∧
    CMJetError (fun r : ↥S => ∑ j, r.val j) A (A * (B * (p : ℝ))) ((1/2 : ℝ)^(L+1))
      (cmJetMatrix S a - Z)⁻¹ (cmJetMatrix S b - Z)⁻¹ := by
  intro a b Z
  constructor
  · dsimp only [Z]
    rw [cm_jet_sub_scalar]
    have he : b 0 = ∑ j : Fin (L+1), σ (cmMarkTaylorCoeff d y 0 j.val) * x (.inl ξ)^j.val := by
      simp [b]
    rw [he]
    exact cm_mark_xi_axis p i ξ c σ x R d y L hd hy hf hR hξ hA hB hd' hy' hc hne hsmall
      hsize hW axis S hS hn
  · refine cm_mark_shift_inverse_error S a b hA (by positivity) hsize hne hsmall (by positivity) ?_
    exact cm_mark_taylor_matrix p σ d y (x (.inl ξ)) L (zero_le_one.trans hA) hB (hR _)
      hd' hy' (by linarith) axis S hS

end Q484.Signed
