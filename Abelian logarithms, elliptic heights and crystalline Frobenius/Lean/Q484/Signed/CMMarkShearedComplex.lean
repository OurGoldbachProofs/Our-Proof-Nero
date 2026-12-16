import Q484.Signed.CMMarkShearedSymbol

namespace Q484.Signed
open Q484.HeightGrid

private theorem cm_shear_sum_bound {ι : Type} (S : Finset ι) (f : ι → ℂ) {A : ℝ}
    (h : ∀ i ∈ S, ‖f i‖ ≤ A) : ‖∑ i ∈ S, f i‖ ≤ S.card * A := by
  refine (norm_sum_le _ _).trans ?_
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h

theorem cm_sheared_symbol_complex {I T F Z : Type} [Field F] {m : ℕ}
    (S : Finset (Fin m → ℕ))
    (P : Fin m → Polynomial (MvPolynomial (Fin m) (MvPolynomial (MarkParam I T) F)))
    (W : ↥S → MarkSeries I T F Z) (c : I → F) (J cut : ℕ) (u : Fin m → ℕ)
    (φ : MvPolynomial (MarkParam I T) F →+* ℂ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw : ∀ t h, h ≤ cut → ‖φ ((W t).layer c h)‖ ≤ A)
    (hp : ∀ t : ↥S, ∀ k, ‖cmShearCoeff (fun i => (P i).map (MvPolynomial.map φ)) t.val u k‖ ≤ B^J) :
    ‖φ (cmShearedSymbol S P W c J cut u)‖ ≤
      ((cut+1 : ℕ) : ℝ) * (((2*J+1 : ℕ) : ℝ) * (S.card * (A * B^J))) := by
  classical
  simp only [cmShearedSymbol,map_sum,apply_ite φ,map_zero,map_mul]
  refine (cm_shear_sum_bound _ _ (A := ((2*J+1 : ℕ) : ℝ) * (S.card * (A * B^J))) ?_).trans (by simp)
  intro h hh
  refine (cm_shear_sum_bound _ _ (A := S.card * (A * B^J)) ?_).trans (by simp)
  intro k _
  split
  · refine (cm_shear_sum_bound _ _ (A := A * B^J) ?_).trans (by simp)
    intro t _
    rw [norm_mul]
    refine mul_le_mul (hw t h ?_) ?_ (norm_nonneg _) hA
    · simpa only [Finset.mem_range,Nat.lt_succ_iff] using hh
    · simpa only [cm_shear_coeff_map] using hp t k
  · rw [norm_zero]
    positivity

end Q484.Signed
