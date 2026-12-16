import Q484.Readout.FibreLinear

namespace Q484.Readout
open Q484.Arch MvPolynomial

theorem fibreApproximation {J σ X : Type} [Fintype J] {d : ℕ}
    (index : J → Fin d → σ) (L : J → (Fin d → ℂ) →ₗ[ℂ] ℂ)
    (P : MvPolynomial σ ℂ) (M : ℕ) (z : X → σ → ℂ) (base target : X → ℂ)
    (good : X → Prop) {W B A H : ℝ}
    (hH : 0 ≤ H)
    (hP : ∀ v, (∀ i, ‖v i‖ = 1) → ‖eval v P‖ ≤ B)
    (hW : ∀ x, good x → ∀ j k, ‖z x (index j k)‖ ≤ W)
    (hA : ∀ x, good x → ‖base x‖ ≤ A)
    (hbase : ∀ x, good x → ‖eval (z x) P - base x‖ ≤ H * (1 / 2 : ℝ)^M)
    (ht : ∀ x, good x → base x * Complex.exp (eval (z x) (fibreLinear index L)) = target x) :
    let R := ∑ j, ∑ k, ‖L j (Pi.single k 1)‖
    8 * (R * W) ≤ (M : ℝ) →
    ∃ Q : MvPolynomial σ ℂ, Q.totalDegree ≤ P.totalDegree + M ∧
      (∀ v, (∀ i, ‖v i‖ = 1) → ‖eval v Q‖ ≤ B * Real.exp R) ∧
      ∀ x, good x → ‖eval (z x) Q - target x‖ ≤
        (H * Real.exp (R * W) + 2 * A) * (1 / 2 : ℝ)^M := by
  intro R hs
  have hZ (v : σ → ℂ) (hv : ∀ i, ‖v i‖ = 1) : ‖eval v (fibreLinear index L)‖ ≤ R := by
    simpa only [mul_one] using fibreLinear_bound index L v (W := 1) (fun j k => (hv _).le)
  obtain ⟨hd,hb,he⟩ := fibreCorrection P _ M hP hZ
  refine ⟨_,hd.trans (Nat.add_le_add_left ?_ _),hb,?_⟩
  · simpa only [Nat.mul_one] using Nat.mul_le_mul_left M (fibreLinear_degree index L)
  intro x hx
  have hz := fibreLinear_bound index L (z x) (hW x hx)
  rw [← ht x hx]
  refine (he _ _ _ (hbase x hx) ((mul_le_mul_of_nonneg_left hz (by norm_num)).trans hs)).trans ?_
  exact mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz) hH)
    (mul_le_mul_of_nonneg_left (hA x hx) (by norm_num))) (by positivity)

end Q484.Readout
