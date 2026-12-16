import Mathlib

namespace Q484.Katz
open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

theorem finiteModel {x y : PadicComplex p} (e : VariableChange (PadicComplex p))
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y)
    (hu : IsAlgebraic ℚ (e.u : PadicComplex p)) (hr : IsAlgebraic ℚ e.r)
    (hs : IsAlgebraic ℚ e.s) (ht : IsAlgebraic ℚ e.t) :
    ∃ F : IntermediateField ℚ_[p] (PadicComplex p), FiniteDimensional ℚ_[p] F ∧
      x ∈ F ∧ y ∈ F ∧ (e.u : PadicComplex p) ∈ F ∧ e.r ∈ F ∧ e.s ∈ F ∧ e.t ∈ F := by
  classical
  let S : Finset (PadicComplex p) := {x, y, ↑e.u, e.r, e.s, e.t}
  refine ⟨IntermediateField.adjoin ℚ_[p] (↑S : Set (PadicComplex p)), ?_, ?_⟩
  · apply IntermediateField.finiteDimensional_adjoin
    intro z hz
    have ha : IsAlgebraic ℚ z := by
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    exact ha.isIntegral.tower_top
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      apply IntermediateField.subset_adjoin <;> simp [S]

theorem finiteShortModel {x y : PadicComplex p}
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    ∃ F : IntermediateField ℚ_[p] (PadicComplex p), FiniteDimensional ℚ_[p] F ∧
      x ∈ F ∧ y ∈ F := by
  obtain ⟨F, hf, h₁, h₂, _⟩ := finiteModel (p := p) 1 hx hy
    (show IsAlgebraic ℚ (1 : PadicComplex p) from
      mem_algebraicClosure_iff.mp (one_mem (algebraicClosure ℚ (PadicComplex p))))
    (by exact isAlgebraic_zero)
    (by exact isAlgebraic_zero) (by exact isAlgebraic_zero)
  exact ⟨F, hf, h₁, h₂⟩

end Q484.Katz
