import Q484.Readout.RowRadiusCost
import Q484.Criterion.CorrectedMass

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Criterion
open Q484.Geometry Q484.Readout NumberField MvPolynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {n N : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)

theorem regularTowerEntry (x : FullGrid (Fin n) N) (ψ : L →+* ℂ)
    {r M W mass L₀ : ℝ} {m deg J bits : ℕ} {δ : ℂ} {z : L}
    (hr : 0 < r) (hM : 1 ≤ M) (hrW : r ≤ 1 / (2 * M * W ^ m))
    (hw : rowHeight C Q label x ψ * 2 ^ n ≤ W)
    (hm : 0 ≤ mass) (hδ : ‖δ‖ ≤ L₀)
    (h : ‖ψ z‖ ≤ (((deg : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) *
        (mass * Real.exp ‖δ‖ + 2 / (2 : ℝ)^bits)) *
      ((rowHeight C Q label x ψ * 2 ^ n)^deg / rowGridRadius C Q label x ψ r M m ^ J)) :
    ‖ψ z‖ ≤ (((deg : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) *
        (mass * Real.exp L₀ + 2 / (2 : ℝ)^bits)) * (W^deg / r^J) := by
  have hp : 0 ≤ rowHeight C Q label x ψ := by linarith [two_le_rowHeight C Q label x ψ]
  have hle := (le_mul_of_one_le_right hp (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans hw
  rw [rowGridRadius_eq_of_le C Q label x ψ r M m hM hle hrW] at h
  have hw' := hp.trans hle
  refine h.trans ?_
  gcongr

end Q484.Criterion
