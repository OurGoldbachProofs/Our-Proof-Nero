import Mathlib
open Real MeasureTheory Filter
namespace Leb

theorem filter_error {N : ℕ} (hN : 0 < N) (θ : ℝ) {ρ : ℝ}
    (hr : 0 < ρ) (hr1 : ρ < 1) {f : ℝ → ℝ} (hf : Continuous f)
    (R : ℝ → ℝ) (hi : IntervalIntegrable R volume (-π) π)
    (hb : ∀ s, |R s| ≤ 3)
    (low : ∀ k : ℤ, |k| < 2 * (N:ℤ) → (∫ s in (-π)..π,
      ((R s * f s:ℝ):ℂ) * Complex.exp (Complex.I * k * s)) = 0)
    (trunc : ∀ (D : ℕ) (s : ℝ),
      ‖(∑ k ∈ Finset.Icc (-(D : ℤ)) D, (ρ:ℂ)^k.natAbs * Complex.exp (Complex.I * k * ((s:ℂ)-θ))) -
        ((((1-ρ^2)/(1-2*ρ*Real.cos (θ-s)+ρ^2)):ℝ):ℂ)‖ ≤ 2*ρ^(D+1)/(1-ρ)) :
    |∫ s in (-π)..π, ((1-ρ^2)/(1-2*ρ*Real.cos (θ-s)+ρ^2)) * R s * f s| ≤
      6*ρ^(2*N)/(1-ρ)*(∫ s in (-π)..π, |f s|) := by
  let D := 2*N-1
  let S := Finset.Icc (-(D : ℤ)) D
  let c (k : ℤ) := (ρ:ℂ)^k.natAbs * Complex.exp (-(Complex.I * k * θ))
  let term (k : ℤ) (s : ℝ) :=
    c k * (((R s * f s:ℝ):ℂ) * Complex.exp (Complex.I * k * s))
  have rf := hi.mul_continuousOn hf.continuousOn
  have hrf : IntervalIntegrable (fun s => ((R s * f s:ℝ):ℂ)) volume (-π) π :=
    ⟨rf.1.ofReal,rf.2.ofReal⟩
  have ht : ∀ k ∈ S, IntervalIntegrable (term k) volume (-π) π := by
    intro k _
    exact (hrf.mul_continuousOn (g := fun s => Complex.exp (Complex.I * k * s))
      (by fun_prop)).const_mul _
  have zero : (∫ s in (-π)..π, ∑ k ∈ S, term k s) = 0 := by
    rw [intervalIntegral.integral_finsetSum ht]
    apply Finset.sum_eq_zero
    intro k hk
    obtain ⟨a,b⟩ := Finset.mem_Icc.mp hk
    have lt : |k| < 2 * (N:ℤ) := by rw [abs_lt]; unfold D at a b; omega
    unfold term
    rw [intervalIntegral.integral_const_mul,low k lt,mul_zero]
  have pc : Continuous (fun s => ((1-ρ^2)/(1-2*ρ*Real.cos (θ-s)+ρ^2))) := by
    refine (continuous_const (y := (1-ρ^2))).div (show Continuous (fun s : ℝ => 1-2*ρ*Real.cos (θ-s)+ρ^2) by fun_prop) ?_
    intro s
    have := mul_le_mul_of_nonneg_left (Real.cos_le_one (θ-s)) hr.le
    nlinarith [sq_pos_of_pos (sub_pos.mpr hr1)]
  have hp := rf.continuousOn_mul pc.continuousOn
  have hp' : IntervalIntegrable (fun s => ((((1-ρ^2)/(1-2*ρ*Real.cos (θ-s)+ρ^2)) * (R s * f s):ℝ):ℂ)) volume (-π) π :=
    ⟨hp.1.ofReal,hp.2.ofReal⟩
  have hsum : IntervalIntegrable (fun s => ∑ i ∈ S, term i s) volume (-π) π := by
    rw [show (fun s => ∑ i ∈ S, term i s) = ∑ i ∈ S, term i by ext s : 1; rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum S ht
  simp_rw [mul_assoc ((1-ρ^2)/(1-2*ρ*Real.cos (_-_)+ρ^2))]
  rw [← Real.norm_eq_abs,← Complex.norm_real,← intervalIntegral.integral_ofReal,
    ← sub_zero (∫ s in (-π)..π, ((((1-ρ^2)/(1-2*ρ*Real.cos (θ-s)+ρ^2)) * (R s * f s):ℝ):ℂ)),
    ← zero,← intervalIntegral.integral_sub hp' hsum,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le (by linarith [Real.pi_pos]) _
    ((hf.abs.intervalIntegrable _ _).const_mul _)
  apply Eventually.of_forall
  intro s _
  let W (k : ℤ) := (ρ:ℂ)^k.natAbs * Complex.exp (Complex.I * k * ((s:ℂ)-θ))
  have eq : ∑ k ∈ S, term k s = (∑ k ∈ S, W k) * ((R s * f s:ℝ):ℂ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    unfold term c W
    rw [show Complex.I * (k:ℂ) * ((s:ℂ)-θ) =
      -(Complex.I * k * θ) + Complex.I * k * s by ring, Complex.exp_add]
    ring
  rw [eq,Complex.ofReal_mul,← sub_mul,norm_mul,norm_sub_rev,Complex.norm_real,
    Real.norm_eq_abs,abs_mul]
  have h := trunc D s
  rw [show D+1=2*N by unfold D; omega] at h
  exact (mul_le_mul h (mul_le_mul_of_nonneg_right (hb s) (abs_nonneg _))
    (by positivity) (by positivity)).trans (by right; ring)
#print axioms filter_error
end Leb
