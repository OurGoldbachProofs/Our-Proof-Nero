import Q484.Smooth.JetFourierPhase
import Q484.Smooth.JetDescent
import Q484.Smooth.Principal

namespace Q484.Smooth
open scoped NumberField

variable {G C K A J : Type*} [Group G] [Fintype G] [Fintype C] [Field K] [NumberField K]

theorem jetFourierPhase_den (χ : C → G →* Kˣ) (μ : C → K)
    (hμ : ∀ c, ∃ n : ℕ, n ≠ 0 ∧ μ c ^ n = 1) (i j : G) :
    (Fintype.card G : K) * jetFourierPhase χ μ i j ∈ (integralClosure ℤ K).toSubring := by
  let O := (integralClosure ℤ K).toSubring
  have hn : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hp (c : C) (g : G) : (χ c g : K) ^ Fintype.card G = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
  rw [jetFourierPhase, Matrix.of_apply, Finset.mul_sum]
  apply O.sum_mem
  intro c _
  obtain ⟨n, hn', hc⟩ := hμ c
  have hj : (χ c j : K)⁻¹ ^ Fintype.card G = 1 := by rw [inv_pow, hp, inv_one]
  convert O.mul_mem (O.mul_mem (expDen_root Fintype.card_ne_zero (hp c i))
    (expDen_root hn' hc)) (expDen_root Fintype.card_ne_zero hj) using 1
  field_simp

variable [DecidableEq A] [DecidableEq J]

theorem finiteJetK_den (χ : C → G →* Kˣ) (μ : A → C → K)
    (hμ : ∀ a c, ∃ n : ℕ, n ≠ 0 ∧ μ a c ^ n = 1) (i j : (A × G) × J) :
    (Fintype.card G : K) * finiteJetK J (fun a => jetFourierPhase χ (μ a)) i j ∈
      (integralClosure ℤ K).toSubring := by
  simp only [finiteJetK, Matrix.of_apply]
  split_ifs
  · exact jetFourierPhase_den χ _ (hμ _) _ _
  all_goals simp

variable [Fintype A] [Fintype J] [DecidableEq G]

theorem jetFourierDen (χ : C → G →* Kˣ) (μ : A → C → K)
    (hμ : ∀ a b, ∃ n : ℕ, n ≠ 0 ∧ μ a b ^ n = 1)
    (M : Matrix ((A × G) × J) ((A × G) × J) K) (c T : ℕ)
    (hM : ∀ i j, (c : K) * M i j ∈ (integralClosure ℤ K).toSubring)
    (i j : (A × G) × J) :
    IdealClears (Ideal.span {((Fintype.card G * c ^ T * T.factorial : ℕ) : 𝓞 K)})
      ((finiteJetK J (fun a => jetFourierPhase χ (μ a)) * jetSeriesK T M) i j) := by
  apply idealClears_natCast
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Matrix.mul_apply, Finset.mul_sum]
  let O := (integralClosure ℤ K).toSubring
  apply O.sum_mem
  intro k _
  rw [mul_assoc (Fintype.card G : K), mul_mul_mul_comm]
  exact O.mul_mem (finiteJetK_den χ μ hμ i k) (expDen_clear O M c T hM k j)

end Q484.Smooth
