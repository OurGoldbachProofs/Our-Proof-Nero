import Q484.JointCrystal.GridValue
import Q484.JointCrystal.BoundsAsymptotic
import Q484.JointCrystal.Selection

namespace Q484.JointCrystal
open Q484.Crystal Q484.Criterion Q484.Readout MvPolynomial Filter
noncomputable section

variable {ι κ : Type} [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]

theorem values_eventually (p : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ)
    (D : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ N ≤ m^D, ∀ i : Node ι κ N, ‖gridValue p i‖ ≤ Real.exp m := by
  obtain ⟨c,d,hc,h⟩ := gridValueBound p
  filter_upwards [frame_poly_le_exp (c * 2^d) (D*d)] with m hm
  intro N hN i
  have hle : (N:ℝ) ≤ (m:ℝ)^D := by exact_mod_cast hN
  have h1 : (1:ℝ) ≤ (1+(m:ℝ))^D := one_le_pow₀ (by simp)
  have h2 : (m:ℝ)^D ≤ (1+(m:ℝ))^D :=
    pow_le_pow_left₀ (by positivity) (by simp) _
  have h3 : 1+(N:ℝ) ≤ 2 * (1+(m:ℝ))^D := by linarith
  refine (h N i).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h3 d) hc.le).trans ?_)
  rw [mul_pow, ← pow_mul, ← mul_assoc]
  exact hm

theorem exp_lower_eventually (x : ℂ) (hx : x ≠ 0) :
    ∀ᶠ m : ℕ in atTop, Real.exp (-(m:ℝ)) ≤ ‖x‖ := by
  filter_upwards [frame_poly_le_exp ‖x‖⁻¹ 0] with m hm
  rw [pow_zero,mul_one] at hm
  rw [Real.exp_neg]
  simpa using one_div_le_one_div_of_le (by positivity : 0 < ‖x‖⁻¹) hm

def anchorValue (p : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ)
    (a : MarkIndex ι κ ⊕ Fin 5 → ℕ) : ℂ :=
  aeval (markedEntries (fun i => (a (.inl i) : ℂ))
    (fiveShears (fun i => (a (.inr i) : ℂ)))) p

theorem anchor_eventually (p : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ)
    (a : MarkIndex ι κ ⊕ Fin 5 → ℕ) (ha : anchorValue p a ≠ 0)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hu : U.det ≠ 0) :
    ∀ᶠ m : ℕ in atTop, ∀ N, ∀ b : Node ι κ N, (∀ i, (b i).val = a i) →
      ‖frameForm (coeff p)‖ ≤ Real.exp m ∧
      ‖gridVector (2 * degreeBound p) U b‖ ≤ Real.exp m ∧
      Real.exp (-(m:ℝ)) ≤ ‖U.det ^ degreeBound p * gridValue p b‖ ∧
      Real.exp (-(m:ℝ)) ≤ ‖gridValue p b‖ := by
  let v := tensorPower (2 * degreeBound p)
    (rawFrame U (fiveShears (fun i => (a (.inr i) : ℂ)))
      (fun i => (a (.inl i) : ℂ)))
  filter_upwards [frame_poly_le_exp ‖frameForm (coeff p)‖ 0, frame_poly_le_exp ‖v‖ 0,
    exp_lower_eventually _ (mul_ne_zero (pow_ne_zero (degreeBound p) hu) ha),
    exp_lower_eventually _ ha] with m hop hv hl hb
  intro N b h
  have eq : gridValue p b = anchorValue p a := by
    simp only [gridValue, gridEntries, anchorValue, h]
  have ev : gridVector (2 * degreeBound p) U b = v := by
    have hs : shearAt b = fun i => (a (.inr i) : ℂ) := by
      funext i
      rw [shearAt,h]
    have hm : markAt b = fun i => (a (.inl i) : ℂ) := by
      funext i
      rw [markAt,h]
    simp only [v, gridVector, hs, hm]
  rw [eq,ev]
  exact ⟨by simpa using hop, by simpa using hv, hl,hb⟩

end
end Q484.JointCrystal
