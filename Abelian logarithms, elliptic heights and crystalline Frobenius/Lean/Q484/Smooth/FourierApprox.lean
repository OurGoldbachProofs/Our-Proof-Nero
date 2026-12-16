import Q484.Arch.GridJet
import Q484.Arch.ShiftedJet
import Q484.FourierCut.Polynomial

namespace Q484.Smooth
open Q484.Arch Q484.FourierCut UnitAddTorus

variable {F I Y : Type*} [Field F] [DecidableEq I] {d J L q bad : ℕ} {H : ℝ}

theorem fourierApprox_symbol {v : Fin d → Fin d → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hv : ∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ K)
    (u : Fin d → ℤ) (hu : u ∈ retainedModes d L) :
    (∑ i, ‖complexSymbol v axisFrequency u i‖) ≤ (d : ℝ) * (K * L) := by
  have h (i : Fin d) : ‖complexSymbol v axisFrequency u i‖ ≤ K * L :=
    (norm_complexSymbol hv u i).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (retained_radius.mp hu)) hK)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem fourierApprox_bound (S : Finset (Fin d → ℕ)) (idx : Y ≃ I × ↥S)
    (p : Equiv.Perm I) (point : I → Fin d → ℝ) (c : (Fin d → ℤ) → ℂ)
    (z : (Fin d → ℤ) → Fin d → ℂ)
    (hz : ∀ u ∈ retainedModes d L, (∑ i, ‖z u i‖) ≤ H) (y x : Y) :
    ‖shiftedJet S idx p (gridFourier L (fun a u => c u * realPhase (point a) u) z) y x‖ ≤
      (∑ u ∈ retainedModes d L, ‖c u‖) * Real.exp H := by
  rw [shiftedJet, Matrix.of_apply]
  split
  · unfold gridFourier
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu => ?_)
    rw [norm_mul, norm_mul, norm_realPhase, mul_one]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (Real.exp_le_exp.mpr (hz u hu))) (norm_nonneg _)
    rw [norm_prod, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [norm_div, norm_pow, Complex.norm_natCast]
    exact Real.pow_div_factorial_le_exp _ (norm_nonneg _) _
  · rw [norm_zero]
    positivity

variable [Fintype I] [Fintype Y]

theorem fourierApprox (S : Finset (Fin d → ℕ)) (hj : ∀ k ∈ S, (∑ i, k i) ≤ J)
    (idx : Y ≃ I × ↥S) (p : Equiv.Perm I) (badSet : Finset I) (hbad : badSet.card ≤ bad)
    (τ : F →+* ℂ) (a : I → (Fin d → ℕ) → F) (point : I → Fin d → ℝ)
    (c : (Fin d → ℤ) → ℂ) (z : (Fin d → ℤ) → Fin d → ℂ)
    (hz : ∀ u ∈ retainedModes d L, (∑ i, ‖z u i‖) ≤ H)
    (hgood : ∀ x ∉ badSet, ∀ k : Fin d → ℕ, (∑ i, k i) ≤ J →
      ‖τ (a x k) - gridFourier L (fun b u => c u * realPhase (point b) u) z x k‖ ≤
        (1 / 2 : ℝ) ^ q) :
    ∃ D E : Matrix Y Y ℂ, (shiftedJet S idx p a).map τ =
        shiftedJet S idx p (gridFourier L (fun b u => c u * realPhase (point b) u) z) + D + E ∧
      D.rank ≤ bad * S.card ∧ (∀ y x, ‖E y x‖ ≤ (1 / 2 : ℝ) ^ q) ∧
      ∀ y x, ‖shiftedJet S idx p (gridFourier L (fun b u => c u * realPhase (point b) u) z) y x‖ ≤
        (∑ u ∈ retainedModes d L, ‖c u‖) * Real.exp H := by
  classical
  have hp := fourierApprox_bound S idx p point c z hz
  obtain ⟨D,E,he,hr,hε,_⟩ := letter_decomposition S idx badSet τ (shiftedJet S idx p a)
    _ (δ := (1 / 2 : ℝ) ^ q) (by positivity) hp (by
      intro x hx y
      simp only [shiftedJet, Matrix.of_apply]
      split
      · exact hgood _ hx _ ((Finset.sum_le_sum (fun i _ =>
          Nat.sub_le ((idx y).2.val i) ((idx x).2.val i))).trans (hj _ (idx y).2.property))
      · simp only [map_zero, sub_zero, norm_zero]
        positivity)
  exact ⟨D,E,he,hr.trans (Nat.mul_le_mul_right _ hbad),hε,hp⟩

theorem fourierApprox_retained {B : ℕ} {Ω : Set (Fin d → ℝ)} {η : ℝ}
    (S : Finset (Fin d → ℕ)) (hj : ∀ k ∈ S, (∑ i, k i) ≤ J)
    (idx : Y ≃ I × ↥S) (p : Equiv.Perm I) (badSet : Finset I) (hbad : badSet.card ≤ bad)
    (τ : F →+* ℂ) (a : I → (Fin d → ℕ) → F) (point : I → Fin d → ℝ)
    (v : Fin d → Fin d → ℂ) (f : (Fin d → ℂ) → ℂ) (hr : retainedJets Ω η L B q J v f)
    (hpoint : ∀ x ∉ badSet, 3 * η ≤ Metric.infDist (point x) Ωᶜ)
    (hjet : ∀ x ∉ badSet, ∀ k : Fin d → ℕ, (∑ i, k i) ≤ J →
      τ (a x k) = holoMultiDeriv v k f (fun j => (point x j : ℂ)) / ∏ i, ((k i).factorial : ℂ))
    (hz : ∀ u ∈ retainedModes d L, (∑ i, ‖complexSymbol v axisFrequency u i‖) ≤ H) :
    ∃ c : (Fin d → ℤ) → ℂ, (∀ u, ‖c u‖ ≤ (2 : ℝ) ^ B) ∧
    ∃ D E : Matrix Y Y ℂ, (shiftedJet S idx p a).map τ =
        shiftedJet S idx p (gridFourier L (fun b u => c u * realPhase (point b) u)
          (complexSymbol v axisFrequency)) + D + E ∧
      D.rank ≤ bad * S.card ∧ (∀ y x, ‖E y x‖ ≤ (1 / 2 : ℝ) ^ q) ∧
      ∀ y x, ‖shiftedJet S idx p (gridFourier L (fun b u => c u * realPhase (point b) u)
        (complexSymbol v axisFrequency)) y x‖ ≤ (∑ u ∈ retainedModes d L, ‖c u‖) * Real.exp H := by
  obtain ⟨g,hc,hs⟩ := hr
  refine ⟨mFourierCoeff g,hc,fourierApprox S hj idx p badSet hbad τ a point _ _ hz ?_⟩
  intro x hx k hk
  rw [hjet x hx k hk]
  exact hs _ (hpoint x hx) k hk

end Q484.Smooth
