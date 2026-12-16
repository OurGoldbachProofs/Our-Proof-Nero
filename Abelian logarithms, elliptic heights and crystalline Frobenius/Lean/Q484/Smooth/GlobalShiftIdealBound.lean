import Q484.Smooth.GlobalShiftIdeal

namespace Q484.Smooth
open Q484.Arch Matrix

theorem globalShiftLetter_bound {G : Type} [DecidableEq G] {d J : ℕ}
    (ψ : G → ℂ) (w : Fin d → ℂ) (h : ∀ y, ‖ψ y‖ = 1)
    (x y : JetIndex d J × G) :
    ‖globalShiftLetter J ψ w x y‖ ≤ Real.exp (∑ i, ‖w i‖) := by
  unfold globalShiftLetter shiftedJet
  rw [Matrix.of_apply]
  split
  · rw [stationJetCoeff, norm_mul, h, one_mul, norm_prod, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
    rw [norm_div, norm_pow, Complex.norm_natCast]
    exact Real.pow_div_factorial_le_exp _ (norm_nonneg _) _
  · rw [norm_zero]
    exact (Real.exp_pos _).le

theorem globalShiftIdeal_bound {α β G K : Type} [Group G] [Fintype G] [DecidableEq G] [Field K]
    {d N k : ℕ} [NeZero N] (τ : K →+* ℂ) (J : ℕ)
    (χ : α × β → G → G →* Kˣ) (q : α × β → G → Fin d → ZMod N)
    (hq : ∀ r, Function.Bijective (q r)) (M : α × β → Matrix (Fin d) (Fin d) ℂ)
    (e : Fin k ≃ α × β × Fin d) (b : Fin k → ℤ)
    {H : ℝ} (hw : ∀ r : α × β, (∑ j, ‖(M r *ᵥ (fun i => -(b (e.symm (r.1,r.2,i)) : ℂ))) j‖) ≤ H)
    (r : α × β) (x y : JetIndex d J × G) :
    ‖globalShiftIdeal τ J χ q hq M e b r x y‖ ≤ Real.exp H := by
  unfold globalShiftIdeal
  exact (globalShiftLetter_bound _ _ (globalShiftChar_norm τ (χ r) (q r) (hq r) _) x y).trans
    (Real.exp_le_exp.mpr (hw r))

end Q484.Smooth
