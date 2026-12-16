import Q484.Arch.ChartPolynomial
import Q484.Arch.JetOperator
import Q484.Arch.ShiftedJet
import Q484.Readout.DirectChartError

namespace Q484.ChartFull
open Q484.Arch Q484.Readout MvPolynomial

theorem interior {σ F X Λ : Type} [Fintype σ] [Field F] {d : ℕ}
    (ρ : F →+* ℂ) (i : F) (hi : ρ i = Complex.I)
    (P Z : Λ → MvPolynomial σ ℂ) (M bits D J : ℕ)
    (hd : ∀ w, (P w).totalDegree + M * (Z w).totalDegree ≤ D)
    {B R W r ε : ℝ} (hB : 0 ≤ B) (hW : 1 ≤ W)
    (hP : ∀ w z, (∀ j, ‖z j‖ = 1) → ‖eval z (P w)‖ ≤ B)
    (hZ : ∀ w z, (∀ j, ‖z j‖ = 1) → ‖eval z (Z w)‖ ≤ R)
    (S : Finset (Fin d → ℕ)) (hj : ∀ k ∈ S, (∑ l, k l) ≤ J)
    (hr : 0 < r) (hr' : r ≤ 1) (hε : 0 ≤ ε)
    (z : X → (Fin d → ℂ) → σ → ℂ) (f : Λ → X → (Fin d → ℂ) → ℂ)
    (bad : Finset X)
    (K : Λ → ℝ) (good : ∀ w x, x ∉ bad → ∀ v, (∀ j, ‖v j‖ = 1) →
      (∀ j, ‖z x v j‖ ≤ W) ∧ ‖eval (z x v) (P w) - f w x v‖ ≤ K w * (1/2:ℝ)^M ∧
      8 * ‖eval (z x v) (Z w)‖ ≤ (M : ℝ) ∧
      2 / (2 : ℝ) ^ bits * (((D : ℝ) + 1) ^ Fintype.card σ * W ^ D) +
        (K w * Real.exp ‖eval (z x v) (Z w)‖ + 2 * ‖f w x v‖) * (1 / 2 : ℝ) ^ M ≤ ε)
    (a : X → MvPolynomial σ F → (Fin d → ℕ) → F) (b : Λ → X → (Fin d → ℕ) → ℂ)
    (ha : ∀ x ∉ bad, ∀ q v, (∀ j, ‖v j‖ = 1) →
      HasSum (fun k => ρ (a x q k) * (r : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l)
        (eval (z x v) (MvPolynomial.map ρ q)))
    (hb : ∀ w x, x ∉ bad → ∀ v, (∀ j, ‖v j‖ = 1) →
      HasSum (fun k => b w x k * (r : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l)
        (f w x v * Complex.exp (eval (z x v) (Z w)))) :
    ∃ q : Λ → MvPolynomial σ F, ∀ w, (q w).totalDegree ≤ D ∧
      (∀ e, ∃ l n : ℤ, (2 : F) ^ bits * (q w).coeff e = (l : F) + (n : F) * i) ∧
      (∀ τ : F →+* ℂ, (∑ e ∈ (q w).support, ‖τ ((q w).coeff e)‖) ≤
        ((D : ℝ) + 1) ^ Fintype.card σ * (B * Real.exp R + 2 / (2 : ℝ) ^ bits)) ∧
      ∀ x ∉ bad,
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S (fun k => ρ (a x (q w) k))) -
          Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S (b w x))‖ ≤ S.card * (ε / r^J) := by
  classical
  choose q hdeg hden hmass herr using fun w =>
    chart_polynomial ρ i hi (P w) (Z w) M bits D (hd w) hB hW (hP w) (hZ w)
  refine ⟨q, fun w => ⟨hdeg w,hden w,hmass w,?_⟩⟩
  intro x hx
  apply jetMul_opNorm_error S _ _ (by positivity)
  intro j hj' k hk
  let g := fun v => eval (z x v) (MvPolynomial.map ρ (q w)) -
    f w x v * Complex.exp (eval (z x v) (Z w))
  have hs : ∀ v, (∀ l, ‖v l‖ = 1) →
      HasSum (fun t => (ρ (a x (q w) t) - b w x t) * (r : ℂ) ^ (∑ l, t l) *
        ∏ l, v l ^ t l) (g v) := by
    intro v hv
    simpa only [sub_mul,g] using (ha x hx (q w) v hv).sub (hb w x hx v hv)
  have hg : ∀ v, (∀ l, ‖v l‖ = 1) → ‖g v‖ ≤ ε := by
    intro v hv
    obtain ⟨hw,he,hz,hcost⟩ := good w x hx v hv
    obtain ⟨h₁,h₂,h₃⟩ := directChartError (show (0:ℝ) < 1 by norm_num) M _ _ he
    exact (herr w _ _ _ _ 1 (K w) hw zero_lt_one h₁ h₂ hz h₃).trans hcost
  have he := polycircle_series_coeff_le
    (fun t => (ρ (a x (q w) t) - b w x t) * (r : ℂ) ^ (∑ l, t l))
    k g (by simpa using (hs (fun _ => 1) (by simp)).summable.norm) hs hg
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le] at he
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr'
    ((Finset.sum_le_sum (fun l _ => hk l)).trans (hj j hj'))) (norm_nonneg _)).trans he

end Q484.ChartFull


