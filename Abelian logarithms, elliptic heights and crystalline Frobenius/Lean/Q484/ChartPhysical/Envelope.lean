import Q484.ChartPhysical.True
import Q484.Main.RegisterBoxes
import Q484.Main.RegisterWitness
import Q484.PositiveSection.ZeroQEnvelope

namespace Q484.ChartPhysical
open Q484.Readout Q484.Main Q484.Upper Q484.Scales Q484.PositiveSection
open Q484.Smooth Q484.Local Q484.Tensor MvPolynomial
open scoped Classical

theorem shiftBudget {l k r m : ℕ} {T B : Type} (δ : Fin l → ℂ)
    (large : (∑ i, ‖δ i‖) ≤ smoothR m)
    (slot : T → Fin k ↪ Fin r) (idx : Fin r ≃ Fin k × B × Fin l)
    (w : (T × ((Fin k → ℤ) ⊕ Finset (Fin k))) × (Fin k × B)) :
    ‖shiftDelta δ (fun i => -towerShift slot m w.1 (idx.symm (w.2.1,w.2.2,i)))‖ ≤ (m:ℝ)*smoothR m := by
  refine (register_delta_bound (D := 1) (m := m) δ _ ?_).trans ?_
  · intro i
    rw [Int.cast_neg,norm_neg]
    exact shift_register_bound slot m _ _
  · simp only [precision,mul_zero,Real.rpow_zero,mul_one]
    rw [mul_comm (m:ℝ)]
    exact mul_le_mul_of_nonneg_right large (Nat.cast_nonneg _)

theorem rowEnvelope {F I U : Type} [Field F] [NumberField F]
    (q : U → MvPolynomial I F) (bits : U → ℕ) (bitsMax : ℕ)
    (root : F) (hr : root ^ 2 = -1) (hb : ∀ u, bits u ≤ bitsMax)
    (hden : ∀ u a, ∃ b c : ℤ, (2:F)^(bits u) * (q u).coeff a = (b:F) + (c:F)*root)
    (A : ℝ) (r₀ : U → ℝ) (r : ℝ) (hr₀ : ∀ u, r₀ u ≤ r)
    (ha : ∀ (τ : F →+* ℂ) u a, ‖τ ((q u).coeff a)‖ ≤
      Real.exp A * Real.exp (r₀ u) + 2 / (2:ℝ)^(bits u)) :
    let Hq := (bitsMax:ℝ)*Real.log 2 + Real.log (max 1 (Real.exp A * Real.exp r + 2))
    jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) Hq ∧
    ∀ (τ : F →+* ℂ) u a, ‖τ ((q u).coeff a)‖ ≤ Real.exp Hq := by
  intro Hq
  refine ⟨zeroQEnvelope q bits bitsMax root hr hb hden _ (Real.exp_pos A).le r₀ r hr₀
    (fun u τ => ha τ u),?_⟩
  intro τ u a
  have hpos : 0 < max 1 (Real.exp A * Real.exp r + 2) :=
    zero_lt_one.trans_le (le_max_left _ _)
  have hle : Real.log (max 1 (Real.exp A * Real.exp r + 2)) ≤ Hq :=
    le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  refine (ha τ u a).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hr₀ u)) (Real.exp_pos A).le)
    (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))).trans ((le_max_right 1 _).trans ?_))
  exact (Real.log_le_iff_le_exp hpos).mp hle

end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.shiftBudget
#print axioms Q484.ChartPhysical.rowEnvelope
