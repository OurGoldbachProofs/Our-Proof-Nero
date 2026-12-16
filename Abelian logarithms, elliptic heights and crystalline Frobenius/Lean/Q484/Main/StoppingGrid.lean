import Q484.Main.Near
import Q484.Readout.NodeGrowth

namespace Q484.Main
open Filter MvPolynomial Matrix Q484.Readout Q484.Criterion
noncomputable section
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

/-- One threshold works for every choice of the stopping space, every grid
size, and all nodes and determinant multipliers of the indicated growth. -/
theorem eventually_grid {k : ℕ} (τ : ℂ) (U : Matrix ι ι ℂ) (b : ι → ℂ)
    (f : MvPolynomial ι ℚ) (a : ι → ℤ) (fp : K) (Φ : PowerSpace ι k →L[ℂ] ℂ)
    (hne : Φ (sample k τ U (fun i => (a i : ℂ))) ≠ 0) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → m ≤ 2*n →
    ∀ W : Submodule ℂ (PowerSpace ι k),
    (∀ u : ι → ℂ, ∀ x ∈ W, tensorShear k u x ∈ W) →
    Metric.infDist (sample k τ U b) (W : Set _) ≤ ((2:ℝ)^(n^5))⁻¹ →
    ∀ (count : ℕ) (nodes : Fin count → ι → ℂ) (d : Option (Fin count) → ℂ),
    (∀ i, ‖nodes i‖ ≤ (m:ℝ)^D) → (∀ i, ‖d i‖ ≤ (m:ℝ)^D) →
    TraceData fp W Φ d
      (fun i => aeval (Option.elim i (fun j => (a j : ℂ)) nodes) f)
      (fun i => sample k τ U (Option.elim i (fun j => (a j : ℂ)) nodes)) none
      ((2:ℝ)^(m^4))⁻¹ →
    Nonempty (GridLevel k τ U b f a fp Φ) := by
  let z : ι → ℂ := fun i => (a i : ℂ)
  obtain ⟨r, hr⟩ := node_growth k τ U b f z (D+1)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hr.and (eventually_anchor_bounds Φ _ hne))
  let e := r + D + 1
  have hz := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop ‖z‖)
  filter_upwards [eventually_ge_atTop 32, eventually_ge_atTop e,
    eventually_ge_atTop N, hz] with n hn he hNn hzn
  intro m hnm hm W stable close count nodes d hnodes hd trace
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  obtain ⟨growth, bound⟩ := hN m (hNn.trans hnm)
  obtain ⟨hΦ, hZ, hmain⟩ := bound e (by unfold e; omega)
  obtain ⟨v, hv, hsmall, hprec⟩ := near_space W _ hn hnm hm he close
  have hnz (i : Option (Fin count)) :
      ‖Option.elim i z nodes‖ ≤ (m:ℝ)^(D+1) := by
    cases i with
    | none =>
      refine (show ‖z‖ ≤ (n:ℝ) from hzn).trans ?_
      refine (show (n:ℝ) ≤ m by exact_mod_cast hnm).trans ?_
      simpa using (pow_le_pow_right₀ h1 (show 1 ≤ D+1 by omega))
    | some i => exact (hnodes i).trans (pow_le_pow_right₀ h1 (Nat.le_succ _))
  have hge : (m : ℝ)^r ≤ (m:ℝ)^e := pow_le_pow_right₀ h1 (by unfold e; omega)
  exact ⟨assembleLevel τ U b f a fp Φ count nodes d W stable v hv
    ((m:ℝ)^e) _ (one_le_pow₀ h1) hsmall hprec hΦ hZ hmain
    (fun i => (hd i).trans (pow_le_pow_right₀ h1 (by unfold e; omega)))
    (fun i => (growth _ (hnz i)).1.trans hge)
    (fun i => (growth _ (hnz i)).2.trans hge) trace⟩

end
end Q484.Main
