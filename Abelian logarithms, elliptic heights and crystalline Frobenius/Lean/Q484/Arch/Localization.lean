import Q484.Arch.Uniform
import Q484.Arch.FourierJet
import Q484.Tensor.Rank

namespace Q484.Arch

/-- L875–879. Rows of the original jet grid and character indices
are enumerated by the same finite type. The exceptional blocks are
specified by columns in the original basis. The change of basis uses
U and V. Its condition number may be bounded before fixing L. -/
theorem chart_localization {α : Type*} [Fintype α] [DecidableEq α]
    {d N L R m H q : ℕ} (ν : α → Fin d → ℕ) (hν : Function.Injective ν)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m ^ 2)
    (c : (Fin d → ℤ) → ℂ) (hc : ∀ u, ‖c u‖ ≤ (2 : ℝ) ^ H)
    (A F U V : Matrix (α × (Fin d → Fin N)) (α × (Fin d → Fin N)) ℂ)
    (bad : Finset (α × (Fin d → Fin N)))
    (hbad : bad.card * R ^ 40 ≤ Fintype.card (α × (Fin d → Fin N)))
    (hgood : ∀ x ∉ bad, ∀ y, ‖A y x - F y x‖ ≤ (1 / 2 : ℝ) ^ q)
    (hshift : ∀ x ∉ boxBad α d (axisBad N L R), ∀ y,
      (U * F * V) y x = (∑ u ∈ retainedModes d L, c u • modeMatrix (frequency ν) u) y x) :
    let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := α × (Fin d → Fin N))
    let n := Fintype.card (α × (Fin d → Fin N))
    ∃ E B C : Matrix (α × (Fin d → Fin N)) (α × (Fin d → Fin N)) ℂ,
      U * (A - E) * V = B + C ∧
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → B x y = 0) ∧
      C.rank * R ^ 40 ≤ (2 * d + 1) * n ∧
      ‖T E‖ ≤ n * (1 / 2 : ℝ) ^ q ∧
      ‖T B‖ ≤ (2 * (m : ℝ) ^ 2 + 1) ^ d * 2 ^ H ∧
      ‖T C‖ ≤ ‖T U‖ * (‖T A‖ + n * (1 / 2 : ℝ) ^ q) * ‖T V‖ +
        (2 * (m : ℝ) ^ 2 + 1) ^ d * 2 ^ H := by
  intro T n
  let E : Matrix (α × (Fin d → Fin N)) (α × (Fin d → Fin N)) ℂ :=
    Matrix.of fun y x => if x ∈ bad then 0 else A y x - F y x
  have he : ‖T E‖ ≤ n * (1 / 2 : ℝ) ^ q := by
    apply jetMatrix_opNorm_le E (by positivity)
    intro y x
    by_cases hx : x ∈ bad
    · simp [E, hx] <;> positivity
    · simpa [E, hx] using hgood x hx y
  have hD : (A - E - F).rank ≤ bad.card := by
    apply Q484.Local.offBox_rank
    intro x hx y
    simp [E, hx] <;> abel
  obtain ⟨B, hdiag, hrank, hmB, _⟩ :=
    retained_localization ν hν hl hr hn hm c hc (U * F * V) hshift
  refine ⟨E, B, U * (A - E) * V - B, by abel, hdiag,
    ?_, he, hmB, ?_⟩
  · have hid : U * (A - E) * V - B =
        (U * F * V - B) + U * (A - E - F) * V := by
      rw [Matrix.mul_sub U (A - E) F, Matrix.sub_mul]
      abel
    rw [hid]
    have hr' : (U * (A - E - F) * V).rank ≤ bad.card :=
      (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hD)
    refine (Nat.mul_le_mul_right _ (Q484.Tensor.rankSumBound _ _)).trans ?_
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hrank ((Nat.mul_le_mul_right _ hr').trans hbad)
  · rw [map_sub, map_mul, map_mul, map_sub]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hmB)
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add le_rfl he)) (norm_nonneg _))

end Q484.Arch
