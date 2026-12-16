import Q484.Height.StageGrid
import Q484.Criterion.SelectedJets

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Criterion MvPolynomial
open scoped Classical
variable {I J : Type} [Finite I] [Finite J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem grid_arithmetic {K : Type} [Field K] {fp : K} {r : ℕ}
    {W : Submodule ℂ (MarkPower I J r)} {Φ : MarkPower I J r →L[ℂ] ℂ}
    {U : Matrix (Fin 2) (Fin 2) ℂ} {f : MvPolynomial (MarkIndex I J) ℚ} {radius : ℝ}
    (a : MarkIndex I J → ℤ) (m L D : ℕ) (hm : 1 ≤ m) (hl : L ≤ m^D)
    (ha : ∀ y, ‖(a y : ℂ)‖ ≤ (m:ℝ)^D)
    (h : Nonempty (TraceData fp W Φ (fun _ : Option (MarkIndex I J → Fin L) => 1)
      (fun i => aeval (gridPoint a i) f) (fun i => markedSample r U (gridPoint a i)) none radius)) :
    ∃ (N : ℕ) (nodes : Option (Fin N) → MarkIndex I J → ℂ) (d : Option (Fin N) → ℂ),
      nodes none = (fun i => (a i : ℂ)) ∧ (∀ i, ‖d i‖ ≤ (m:ℝ)^D) ∧
      (∀ i y, ‖nodes i y‖ ≤ (m:ℝ)^D) ∧
      Nonempty (TraceData fp W Φ d (fun i => aeval (nodes i) f)
        (fun i => markedSample r U (nodes i)) none radius) := by
  letI := Fintype.ofFinite (MarkIndex I J → Fin L)
  let e := Fintype.equivFin (MarkIndex I J → Fin L)
  let nodes := fun i => gridPoint a (Option.map e.symm i)
  refine ⟨_, nodes, fun _ => 1, rfl, ?_, ?_, ?_⟩
  · intro i
    rw [norm_one]
    exact one_le_pow₀ (by exact_mod_cast hm)
  · intro i y
    cases i with
    | none => exact ha y
    | some j =>
      change ‖((e.symm j y).val : ℂ)‖ ≤ (m : ℝ)^D
      rw [Complex.norm_natCast]
      exact_mod_cast le_trans (e.symm j y).isLt.le hl
  · obtain ⟨T⟩ := h
    refine ⟨T.transport _ _ _ none (Option.map e) ?_⟩
    intro i
    cases i with
    | none => rfl
    | some j => simp [transformedSample, nodes]

end Q484.HeightGrid
