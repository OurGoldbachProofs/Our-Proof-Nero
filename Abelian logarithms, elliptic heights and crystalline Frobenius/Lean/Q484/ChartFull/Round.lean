import Q484.Readout.RowOrbitBound
import Q484.Quant.Support

namespace Q484.ChartFull
open Q484.Arch Q484.Readout MvPolynomial

theorem denominatorLog (bits : ℕ) :
    Real.log ((2 : ℝ) ^ bits) ≤ (bits : ℝ) := by
  rw [Real.log_pow]
  have h : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  simpa using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) bits)

theorem massLog {D n : ℕ} {A m : ℝ} (ha : 0 ≤ A) (hm : 0 ≤ m)
    (h : m ≤ ((D : ℝ) + 1)^n * A) :
    Real.log (1 + m) ≤ (n : ℝ) * D + Real.log (1 + A) := by
  have hone : 1 ≤ ((D : ℝ) + 1)^n :=
    one_le_pow₀ (by simp)
  have hle : 1 + m ≤ ((D : ℝ) + 1)^n * (1 + A) := by
    rw [mul_add, mul_one]
    exact add_le_add hone h
  refine (Real.log_le_log (by positivity) hle).trans ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (by simpa using Real.log_le_sub_one_of_pos (show 0 < (D : ℝ) + 1 by positivity))
    (Nat.cast_nonneg n)) le_rfl

/-- Extract the actual family supplied by the rounded jet construction, keeping
the original expansions and a single denominator across all frequencies. -/
theorem roundFamily {σ F X Y W : Type} [Fintype σ] [Field F] [DecidableEq X] {d : ℕ}
    {S : Finset (Fin d → ℕ)} {idx : Y ≃ X × ↥S} {p : W → Equiv.Perm X}
    {i : F} {bits D : ℕ} {rad : X → (F →+* ℂ) → ℝ}
    {chart : X → (F →+* ℂ) → (Fin d → ℂ) → σ → ℂ}
    {U : W → Matrix Y Y F} {A : W → ℝ}
    (h : ∀ w, jetPresentationBound S idx (p w) i bits D rad chart (U w) (A w)) :
    ∃ (a : W → X → (Fin d → ℕ) → F) (q : W → MvPolynomial σ F), ∀ w,
      U w = shiftedJet S idx (p w) (a w) ∧ (q w).totalDegree ≤ D ∧
      (∀ ψ : F →+* ℂ, (∑ j ∈ (q w).support, ‖ψ ((q w).coeff j)‖) ≤
        ((D : ℝ) + 1)^Fintype.card σ * A w) ∧
      (∀ j, ∃ l n : ℤ, (2 : F)^bits * (q w).coeff j = (l : F) + (n : F) * i) ∧
      (∀ ψ : F →+* ℂ, Real.log (1 + ∑ j ∈ (q w).support, ‖ψ ((q w).coeff j)‖) ≤
        (Fintype.card σ : ℝ) * D + Real.log (1 + A w)) ∧
      ∀ x (ψ : F →+* ℂ) (v : Fin d → ℂ), (∀ l, ‖v l‖ = 1) →
        HasSum (fun k => ψ (a w x k) * (rad x ψ : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l)
          (eval (chart x ψ v) (MvPolynomial.map ψ (q w))) := by
  classical
  unfold jetPresentationBound at h
  choose a q hq using h
  refine ⟨a, q, fun w => ?_⟩
  obtain ⟨hu, hd, hc, hden, he⟩ := hq w
  have ha (ψ : F →+* ℂ) : 0 ≤ A w := (norm_nonneg _).trans (hc ψ 0)
  have hcard : ((q w).support.card : ℝ) ≤ ((D : ℝ) + 1)^Fintype.card σ := by
    exact_mod_cast Q484.Quant.supportCardBound (q w) hd
  have hm (ψ : F →+* ℂ) : (∑ j ∈ (q w).support, ‖ψ ((q w).coeff j)‖) ≤
      ((D : ℝ) + 1)^Fintype.card σ * A w := by
    refine (Finset.sum_le_sum (s := (q w).support) fun j _ => hc ψ j).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (ha ψ)
  exact ⟨hu, hd, hm, hden, fun ψ => massLog (ha ψ)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hm ψ), he⟩

end Q484.ChartFull

