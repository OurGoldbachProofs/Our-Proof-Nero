import Q484.Signed.CMMarkTaylorShift
import Q484.Signed.CMMarkPair
import Q484.HeightGrid.MarkCombine

namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal MvPolynomial NumberField

variable {I J F K : Type} [Field F] [NumberField F]
    [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {base N factor cut : ℕ}

theorem cm_mark_torus_unit (ξ : MarkIndex I J) (c : I → F) (σ : F →+* K)
    (x : MarkParam I J → K) (R : MarkParam I J → ℝ) (w : F) (L : ℕ)
    (hw : ∃ z : 𝓞 F, (N : F) * w = algebraMap (𝓞 F) F z)
    (hf : 1 ≤ factor) (hR : ∀ i, 0 ≤ R i)
    (hξ : ‖x (.inl ξ)‖ ≤ R (.inl ξ) * (1/2))
    (hw' : ‖σ w‖ * (p : ℝ) * R (.inl ξ) ≤ 1) :
    MatrixExpansion c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut 0 0 1
      (Matrix.of fun (_ _ : Unit) => ∑ n : Fin (L+1),
        (σ w * x (.inl ξ))^n.val / (n.val.factorial : K)) := by
  have H := cm_mark_taylor_shift (base := base) (cut := cut) (r := 0)
    (A := 1) (B := 1) p ξ c σ x R (fun _ => 1) w 0 L
    (fun n => ⟨((base^(n+0) : ℕ) : 𝓞 F), by simp⟩) hw hf hR hξ
    zero_le_one zero_le_one (fun _ => by simp) (by simpa using hw')
  simpa [cmMarkTaylorCoeff, mul_pow, map_div₀, div_mul_eq_mul_div] using H

theorem cm_mark_torus_pair (ξ η : MarkIndex I J) (c : I → F) (σ : F →+* K)
    (x : MarkParam I J → K) (R : MarkParam I J → ℝ) (w : F) (L : ℕ)
    (hw : ∃ z : 𝓞 F, (N : F) * w = algebraMap (𝓞 F) F z)
    (hf : 1 ≤ factor) (hR : ∀ i, 0 ≤ R i)
    (hξ : ‖x (.inl ξ)‖ ≤ R (.inl ξ) * (1/2))
    (hη : ‖x (.inl η)‖ ≤ R (.inl η) * (1/2))
    (hw' : ‖σ w‖ * (p : ℝ) * R (.inl ξ) * R (.inl η) ≤ 1) :
    MatrixExpansion c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut 0 0 1
      (Matrix.of fun (_ _ : Unit) => ∑ n : Fin (L+1),
        (σ w * x (.inl ξ) * x (.inl η))^n.val / (n.val.factorial : K)) := by
  let M := fun n : Fin (L+1) => Matrix.of fun (_ _ : Unit) =>
    σ (w^n.val / (n.val.factorial : F)) * (x (.inl ξ)^n.val * x (.inl η)^n.val)
  have he : (Matrix.of fun (_ _ : Unit) => ∑ n : Fin (L+1),
      (σ w * x (.inl ξ) * x (.inl η))^n.val / (n.val.factorial : K)) =
      ∑ n, M n := by
    ext i j
    rw [Matrix.sum_apply, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro n _
    simp [M, mul_pow, map_div₀, div_mul_eq_mul_div, mul_assoc]
  rw [he]
  refine MatrixExpansion.sum _ (fun n => ?_) zero_le_one
  refine MatrixExpansion.cmPair ξ η n.val n.val (w^n.val / (n.val.factorial : F))
    c σ x R 1 ?_ hf hR hξ hη ?_
  · obtain ⟨z,hz⟩ := hw
    obtain ⟨m,hm⟩ := Nat.factorial_dvd_factorial (Nat.le_add_right n.val n.val)
    refine ⟨(base : 𝓞 F)^(n.val+n.val) * m * (N : 𝓞 F)^n.val * z^n.val, ?_⟩
    rw [hm, map_mul, map_pow, ← hz]
    have hn : (n.val.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr n.val.factorial_ne_zero
    simp only [Nat.add_zero, Nat.factorial_zero, Nat.cast_mul, Nat.cast_pow, Nat.cast_one,
      map_mul, map_pow, map_natCast, pow_add, mul_pow]
    field_simp
    <;> ring
  · have h := cm_mark_taylor_norm p σ (fun _ => 1) w 0 n.val (A := 1) (B := 1)
      zero_le_one zero_le_one (mul_nonneg (hR (.inl ξ)) (hR (.inl η)))
      (fun _ => by simp) (by simpa [mul_assoc] using hw')
    simpa [cmMarkTaylorCoeff, mul_pow, mul_assoc] using h

end Q484.Signed

