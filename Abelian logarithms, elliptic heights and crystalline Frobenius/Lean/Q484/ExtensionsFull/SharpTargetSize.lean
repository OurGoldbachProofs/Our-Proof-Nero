import Q484.Smooth.GlobalFull
import Q484.Scales.Paper

namespace Q484.ExtensionsFull
open Q484.Smooth Q484.Scales Filter

theorem sharpTargetSize {m D : ℕ → ℕ} (scale : PaperScale m D) (k d e : ℕ) :
    ∀ᶠ j in atTop,
      ∀ (direction : (Fin k → Fin d) → ℂ) (M : Fin k → Matrix (Fin d) (Fin d) ℂ),
      (∀ g, ‖direction g‖ ≤ (m j : ℝ)^e) →
      (∀ t i l, ‖M t i l‖ ≤ (m j : ℝ)^e) →
      ∀ ε : ℝ, ε ≤ 1 → ∀ g, ‖globalFullTransform M direction g‖ + ε ≤ (2 : ℝ)^(m j) := by
  have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) (e*k+e+1)
    (by norm_num : (1 : ℝ) < 2)
  filter_upwards [scale.m_top.eventually (h.def zero_lt_one),
    scale.m_top.eventually (eventually_ge_atTop (d^k+1))] with j hp hm
  change ‖(m j : ℝ)^(e*k+e+1)‖ ≤ 1 * ‖(2 : ℝ)^(m j)‖ at hp
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul] at hp
  have hm' : (d : ℝ)^k + 1 ≤ (m j : ℝ) := by exact_mod_cast hm
  have hm₁ : 1 ≤ (m j : ℝ) := by exact_mod_cast (show 1 ≤ m j by omega)
  intro direction M hdir hM ε hε g
  have hsum : ‖globalFullTransform M direction g‖ ≤ (d : ℝ)^k * (m j : ℝ)^(e*k+e) := by
    unfold globalFullTransform
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin k → Fin d, ((m j : ℝ)^e)^k * (m j : ℝ)^e := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, norm_prod]
        refine mul_le_mul ?_ (hdir i) (norm_nonneg _) (by positivity)
        simpa using Finset.prod_le_prod₀ (s := Finset.univ)
          (fun t _ => norm_nonneg (M t (i t) (g t))) (fun t _ => hM t (i t) (g t))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, pow_add, pow_mul]
  refine (add_le_add hsum (hε.trans (one_le_pow₀ hm₁ (n := e*k+e)))).trans ?_
  rw [← add_one_mul]
  exact (mul_le_mul_of_nonneg_right hm' (by positivity)).trans (by rwa [pow_succ'] at hp)

end Q484.ExtensionsFull
