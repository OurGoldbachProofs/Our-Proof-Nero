import Q484.PositiveSection.MovingColumn
import Q484.Scales.Absorption

namespace Q484.Readout
open Q484.Smooth Q484.Scales Q484.PositiveSection MvPolynomial Filter

theorem nodeCoefficientMass {V F : Type} [Fintype V] [Field F]
    (ψ : F →+* ℂ) (q : MvPolynomial V F) {D : ℕ} {H : ℝ}
    (hd : q.totalDegree ≤ D) (h : ∀ a, ‖ψ (q.coeff a)‖ ≤ Real.exp H) :
    simplexMass (MvPolynomial.map ψ q) ≤ Real.exp (Fintype.card V * (D:ℝ) + H) := by
  have hm := movingColumn ψ (fun _ : Unit => q) D (Real.exp_pos H).le
    (fun a => by simpa using h a) (fun a j hj => by
      have hc : q.coeff a = 0 := by
        by_contra hn
        exact hj.not_ge ((le_degreeOf_of_mem_support j (mem_support_iff.mpr hn)).trans
          ((degreeOf_le_totalDegree q j).trans hd))
      simp [hc])
  simp only [Fintype.sum_unique] at hm
  rw [Real.exp_add, Real.exp_nat_mul]
  exact hm.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (D:ℝ)) _) (Real.exp_pos _).le)

theorem nodeCoefficientScale {m d : ℕ → ℕ} (scale : PaperScale m d)
    (V : Type) [Fintype V] (α : ℝ) (u : ℕ) :
    ∀ᶠ j in atTop,
      let R := smoothR (m j)
      let P := precision α (m j) (d j)
      ∀ {F : Type} [Field F] (ψ : F →+* ℂ) (q : MvPolynomial V F)
        {D : ℕ} {H : ℝ}, q.totalDegree ≤ D → (∀ a, ‖ψ (q.coeff a)‖ ≤ Real.exp H) →
          (D:ℝ) ≤ P*R^u → H ≤ P*R^u →
          simplexMass (MvPolynomial.map ψ q) ≤ (2:ℝ)^(P*R^(u+1)) := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  filter_upwards [(smooth_top.comp scale.m_top).eventually
    (eventually_ge_atTop (((Fintype.card V:ℝ)+1) / Real.log 2))] with j hr
  intro R P F _ ψ q D H hd hh hD hH
  refine (nodeCoefficientMass ψ q hd hh).trans ?_
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), Real.exp_le_exp]
  have hc : (Fintype.card V:ℝ) + 1 ≤ R * Real.log 2 := (div_le_iff₀ hl).mp hr
  calc
    _ ≤ (Fintype.card V:ℝ) * (P*R^u) + P*R^u :=
      add_le_add (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)) hH
    _ = ((Fintype.card V:ℝ)+1) * (P*R^u) := by ring
    _ ≤ (R*Real.log 2) * (P*R^u) :=
      mul_le_mul_of_nonneg_right hc ((Nat.cast_nonneg _).trans hD)
    _ = _ := by rw [pow_succ]; ring

end Q484.Readout
