import Q484.HeightGrid.JetTransport

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial
variable {I J : Type} [Finite I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem stable_marked_near (row col : J → I) (r : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (ha : aeval (fun j => (a j : ℂ)) f ≠ 0) (L : ℕ)
    (W : Submodule ℂ (MarkPower I J r)) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (read : ∀ z, Φ (markedSample r U z) = U.det ^ r * aeval z f)
    (T : Option (MarkParam I J → Fin L) → MarkPower I J r →L[ℂ] MarkPower I J r)
    (stable : ∀ i, ∀ z ∈ W, T i z ∈ W) (h v : MarkPower I J r) (hv : v ∈ W)
    (radius : ℝ) :
    let Z := fun i : Option (MarkParam I J → Fin L) =>
      markedSample r U (projectMarks (fullPoint a i))
    let g := fun i : Option (MarkParam I J → Fin L) => aeval (projectMarks (fullPoint a i)) f
    (∀ i, Z i = T i h) →
    ‖Φ‖ * (‖T none‖ * ‖h - v‖) < ‖Φ (Z none)‖ / 2 →
    (∀ i, (1 + ‖Φ‖ / (‖Φ (Z none)‖ / 2) * (‖Z none‖ + ‖T none‖ * ‖h - v‖)) *
      (‖T i‖ * ‖h - v‖ + ‖g i / g none‖ * (‖T none‖ * ‖h - v‖)) ≤ radius) →
    W ⊓ LinearMap.ker Φ.toLinearMap < W ∧
    ∃ y : (MarkParam I J → Fin L) → MarkPower I J r, (∀ i, y i ∈ W) ∧
      (∀ i, Φ (y i) = 0) ∧ (∀ i, ‖gridTensor row col r U f a (some i) - y i‖ ≤ radius) := by
  intro Z g orbit anchor budget
  by_contra bad
  refine stableCriterion (0 : ℚ) W Φ T stable h v hv (fun _ => 1) g Z orbit none (U.det ^ r) radius
    ha (fun i => read _) anchor (fun i => by simpa using budget i) ?_ rfl
  intro _ strict near
  choose y hy hnear using near
  refine bad ⟨strict, fun i => y (some i), fun i => (hy (some i)).1, fun i => (hy (some i)).2, ?_⟩
  intro i
  rw [gridTensor_eq]
  have h0 : projectMarks (fullPoint a (none : Option (MarkParam I J → Fin L))) =
      (fun j => (a j : ℂ)) := rfl
  simpa only [transformedSample, one_smul, Z, g, h0] using hnear (some i)

end Q484.HeightGrid


