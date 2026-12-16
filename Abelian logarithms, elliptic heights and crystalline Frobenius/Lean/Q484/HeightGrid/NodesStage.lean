import Q484.HeightGrid.Nodes

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Criterion MvPolynomial Filter
open scoped Classical
variable {I J : Type} [Finite I] [Finite J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem grid_arithmetic_eventually {K : Type} [Field K] {fp : K} {r : ℕ}
    {W : ℕ → Submodule ℂ (MarkPower I J r)} {Φ : MarkPower I J r →L[ℂ] ℂ}
    {U : Matrix (Fin 2) (Fin 2) ℂ} {f : MvPolynomial (MarkIndex I J) ℚ}
    (a : MarkIndex I J → ℤ) (scale : ℕ → ℕ) (D : ℕ) (growth : Tendsto scale atTop atTop)
    (h : ∀ᶠ t in atTop, ∃ m, scale t ≤ m ∧ m ≤ 2*scale t ∧ ∃ L, L ≤ m^D ∧
      Nonempty (TraceData fp (W t) Φ (fun _ : Option (MarkIndex I J → Fin L) => 1)
        (fun i => aeval (gridPoint a i) f) (fun i => markedSample r U (gridPoint a i))
        none (((2:ℝ)^(m^4))⁻¹))) :
    ∀ᶠ t in atTop, ∃ m, scale t ≤ m ∧ m ≤ 2*scale t ∧
      ∃ (N : ℕ) (nodes : Option (Fin N) → MarkIndex I J → ℂ) (d : Option (Fin N) → ℂ),
        nodes none = (fun i => (a i : ℂ)) ∧ (∀ i, ‖d i‖ ≤ (m:ℝ)^(D+1)) ∧
        (∀ i y, ‖nodes i y‖ ≤ (m:ℝ)^(D+1)) ∧
        Nonempty (TraceData fp (W t) Φ d (fun i => aeval (nodes i) f)
          (fun i => markedSample r U (nodes i)) none (((2:ℝ)^(m^4))⁻¹)) := by
  have bound : ∀ᶠ t in atTop, ∀ y, ‖(a y : ℂ)‖ ≤ (scale t : ℝ) := by
    apply eventually_all.mpr
    intro y
    obtain ⟨n, hn⟩ := exists_nat_gt ‖(a y : ℂ)‖
    filter_upwards [growth.eventually (eventually_ge_atTop n)] with t ht
    exact hn.le.trans (by exact_mod_cast ht)
  filter_upwards [h, bound, growth.eventually (eventually_ge_atTop 1)] with t ht hb h₁
  obtain ⟨m, hm, hu, L, hl, T⟩ := ht
  have hpos := h₁.trans hm
  refine ⟨m, hm, hu, grid_arithmetic a m L (D+1) hpos
    (hl.trans (pow_le_pow_right₀ hpos (Nat.le_succ D))) ?_ T⟩
  intro y
  refine (hb y).trans ?_
  exact_mod_cast hm.trans (show m ≤ m^(D+1) by
    simpa using pow_le_pow_right₀ hpos (show 1 ≤ D+1 by omega))

end Q484.HeightGrid
