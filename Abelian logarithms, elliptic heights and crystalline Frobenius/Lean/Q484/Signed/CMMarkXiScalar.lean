import Q484.HeightGrid.MarkInverseMatrix

namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal MvPolynomial NumberField

variable {K : Type} [NormedField K] [IsUltrametricDist K] {L : ℕ}

theorem cm_xi_nonzero (a : Fin (L+1) → K) (x c : K)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hx : ‖x‖ ≤ r * (1/2)) (hc : ‖c‖ ≤ s * (1/2)) (hne : c ≠ 0)
    (ha : ∀ j, ‖a j‖ * (s * r^j.val) ≤ 1) :
    (∑ j, a j * x^j.val) - c⁻¹ ≠ 0 := by
  have radius : ‖c * ∑ j, a j * x^j.val‖ < 1 := by
    rw [Finset.mul_sum]
    refine lt_of_le_of_lt ?_ (by norm_num : (1/2:ℝ) < 1)
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by norm_num)
    intro j _
    rw [norm_mul, norm_mul, norm_pow]
    have hx' : ‖x‖ ≤ r := by linarith
    refine (mul_le_mul hc (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hx' _) (norm_nonneg _)) (by positivity) (by positivity)).trans ?_
    linarith only [ha j]
  intro eq
  rw [sub_eq_zero.mp eq, mul_inv_cancel₀ hne, norm_one] at radius
  exact lt_irrefl _ radius

variable {F I J : Type} [Field F] [NumberField F] [CompleteSpace K]
    {base N u v u' v' : ℕ}

theorem cm_xi_scalar (i : I) (ξ : MarkIndex I J) (a : Fin (L+1) → F)
    (c : I → F) (σ : F →+* K) (x : MarkParam I J → K) (R : MarkParam I J → ℝ)
    (hx : ∀ j, ∃ z : 𝓞 F,
      ((base^(j.val+u) * j.val.factorial * N^(j.val+v) : ℕ) : F) * a j = algebraMap (𝓞 F) F z)
    (hc : ∃ z : 𝓞 F, ((base^u' * N^v' : ℕ) : F) * c i = algebraMap (𝓞 F) F z)
    (hu : u+u' ≤ 1) (hv : v+v' ≤ 1) (factor cut : ℕ) (hf : 1 ≤ factor)
    (hR : ∀ j, 0 ≤ R j)
    (hξ : ‖x (.inl ξ)‖ ≤ R (.inl ξ) * (1/2))
    (ha : ∀ j, ‖σ (a j)‖ * (R (.inr i) * R (.inl ξ)^j.val) ≤ 1)
    (hne : σ (c i) ≠ 0) (hsmall : ‖σ (c i)‖ ≤ R (.inr i) * (1/2))
    (hB : R (.inr i) ≤ 1) :
    let z := (∑ j, σ (a j) * x (.inl ξ)^j.val) - (σ (c i))⁻¹
    z ≠ 0 ∧ MatrixExpansion c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut
      0 0 1 (Matrix.of fun (_ _ : Unit) => z⁻¹) := by
  refine ⟨cm_xi_nonzero (fun j => σ (a j)) _ _ (hR _) (hR _) hξ hsmall hne ha, ?_⟩
  exact MatrixExpansion.xiInverse (fun _ _ : Unit => i) (fun _ _ => ξ)
    (fun _ _ => a) c σ x R 1 (fun _ _ => hx) (fun _ _ => hc) hu hv factor cut hf hR
    (fun _ _ => hξ) (fun _ _ => ha) (fun _ _ => hne) (fun _ _ => hsmall) (fun _ _ => hB)

end Q484.Signed
