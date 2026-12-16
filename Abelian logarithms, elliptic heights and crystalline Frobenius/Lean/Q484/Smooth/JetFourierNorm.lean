import Q484.Smooth.JetFourierPhase
import Q484.Smooth.JetDescent

namespace Q484.Smooth

variable {G C K A J : Type*} [Group G] [Fintype G] [Fintype C] [Field K]

theorem jetFourierPhase_norm (τ : K →+* ℂ) (χ : C → G →* Kˣ) (μ : C → K)
    (hμ : ∀ c, ∃ n : ℕ, n ≠ 0 ∧ μ c ^ n = 1)
    (hc : Fintype.card C ≤ Fintype.card G) (i j : G) :
    ‖τ (jetFourierPhase χ μ i j)‖ ≤ 1 := by
  have root (x : K) {n : ℕ} (hn : n ≠ 0) (h : x ^ n = 1) : ‖τ x‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hn).mp
    rw [← norm_pow, ← map_pow, h, map_one, norm_one, one_pow]
  have hχ (c : C) (g : G) : ‖τ (χ c g : K)‖ = 1 := by
    apply root _ (Fintype.card_ne_zero (α := G))
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
  rw [jetFourierPhase, Matrix.of_apply, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _c : C, (Fintype.card G : ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun c _ => ?_
      obtain ⟨n, hn, he⟩ := hμ c
      simp only [map_mul, map_inv₀, map_natCast, norm_mul, norm_inv, Complex.norm_natCast,
        hχ, root _ hn he, inv_one, one_mul, mul_one, le_refl]
    _ ≤ 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← div_eq_mul_inv]
      exact (div_le_one (by exact_mod_cast Fintype.card_pos (α := G) :
        (0 : ℝ) < Fintype.card G)).mpr (by exact_mod_cast hc)

theorem finiteJetK_norm [DecidableEq A] [DecidableEq J]
    (τ : K →+* ℂ) (χ : C → G →* Kˣ) (μ : A → C → K)
    (hμ : ∀ a c, ∃ n : ℕ, n ≠ 0 ∧ μ a c ^ n = 1)
    (hc : Fintype.card C ≤ Fintype.card G) (i j : (A × G) × J) :
    ‖τ (finiteJetK J (fun a => jetFourierPhase χ (μ a)) i j)‖ ≤ 1 := by
  simp only [finiteJetK, Matrix.of_apply]
  split_ifs
  · exact jetFourierPhase_norm τ χ _ (hμ _) hc _ _
  all_goals simp

end Q484.Smooth
