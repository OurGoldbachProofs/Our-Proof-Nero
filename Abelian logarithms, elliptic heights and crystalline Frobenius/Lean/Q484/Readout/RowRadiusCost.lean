import Q484.Readout.RowHeightEquiv

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Readout
open Q484.Geometry
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {n N : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (x : FullGrid (Fin n) N) (ψ : L →+* ℂ)
variable (r₀ M : ℝ) (m : ℕ)

def rowGridRadius : ℝ :=
  min r₀ (1 / (2 * (M * rowHeight C Q label x ψ ^ m)))

theorem rowGridRadius_galois
    (hi : Function.Injective label)
    (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
    (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
    (g : L ≃ₐ[K] L) :
    rowGridRadius C Q label x (ψ.comp g.toRingEquiv.toRingHom) r₀ M m =
      rowGridRadius C Q label (fullGridPerm label hi ho Q hf g x) ψ r₀ M m := by
  unfold rowGridRadius
  rw [rowHeight_galois C Q label x ψ hi ho hf g]

theorem rowGridRadius_pos (hr : 0 < r₀) (hM : 1 ≤ M) :
    0 < rowGridRadius C Q label x ψ r₀ M m := by
  have ht := two_le_rowHeight C Q label x ψ
  have htpos : 0 < rowHeight C Q label x ψ := by linarith
  have hMpos : 0 < M := by linarith
  exact lt_min hr (by positivity)

theorem rowGridRadius_le_one (hr : r₀ ≤ 1) :
    rowGridRadius C Q label x ψ r₀ M m ≤ 1 :=
  le_trans (min_le_left _ _) hr

theorem rowGridRadius_le_inv :
    rowGridRadius C Q label x ψ r₀ M m ≤ 1 / (2 * (M * rowHeight C Q label x ψ ^ m)) :=
  min_le_right _ _

theorem rowGridRadius_eq_of_le {H : ℝ} (hM : 1 ≤ M)
    (hh : rowHeight C Q label x ψ ≤ H) (hr : r₀ ≤ 1 / (2 * M * H ^ m)) :
    rowGridRadius C Q label x ψ r₀ M m = r₀ := by
  have ht := two_le_rowHeight C Q label x ψ
  have htpos : 0 < rowHeight C Q label x ψ := by linarith
  have hMpos : 0 < M := by linarith
  apply min_eq_left
  apply hr.trans
  apply one_div_le_one_div_of_le (by positivity)
  rw [← mul_assoc 2 M]
  gcongr

theorem rowGridRadius_eq_good {H : ℝ} (bad : Finset (FullGrid (Fin n) N)) (hM : 1 ≤ M)
    (hh : ∀ y ∉ bad, rowHeight C Q label y ψ ≤ H) (hr : r₀ ≤ 1 / (2 * M * H ^ m))
    (hx : x ∉ bad) : rowGridRadius C Q label x ψ r₀ M m = r₀ :=
  rowGridRadius_eq_of_le C Q label x ψ r₀ M m hM (hh x hx) hr

theorem rowGridRadius_log_cost (hr : 0 < r₀) (hr' : r₀ ≤ 1) (hM : 1 ≤ M) :
    Real.log (1 / rowGridRadius C Q label x ψ r₀ M m) ≤
      Real.log (1 / r₀) + Real.log (2 * M) + m * Real.log (rowHeight C Q label x ψ) := by
  have ht := two_le_rowHeight C Q label x ψ
  have htpos : 0 < rowHeight C Q label x ψ := by linarith
  have hMpos : 0 < M := by linarith
  have hp := rowGridRadius_pos C Q label x ψ r₀ M m hr hM
  have h1 : 1 ≤ 1 / r₀ := (le_div_iff₀ hr).mpr (by simpa using hr')
  have h2 : 1 ≤ 2 * M * rowHeight C Q label x ψ ^ m :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
  have hb : 1 / rowGridRadius C Q label x ψ r₀ M m ≤
      (1 / r₀) * (2 * M * rowHeight C Q label x ψ ^ m) := by
    unfold rowGridRadius
    rw [← mul_assoc 2 M]
    rcases le_total r₀ (1 / (2 * M * rowHeight C Q label x ψ ^ m)) with h | h
    · rw [min_eq_left h]
      exact le_mul_of_one_le_right (by positivity) h2
    · rw [min_eq_right h, one_div_one_div]
      exact le_mul_of_one_le_left (by positivity) h1
  refine (Real.log_le_log (by positivity) hb).trans (le_of_eq ?_)
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity : 2 * M ≠ 0) (by positivity), Real.log_pow, add_assoc]

end
end Q484.Readout

