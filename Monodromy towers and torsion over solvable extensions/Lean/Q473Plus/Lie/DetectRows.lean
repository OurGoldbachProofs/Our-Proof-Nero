import Q473Plus.Lie.BracketTensor
import Q473Plus.Lie.Equations

namespace Q473Plus.Lie.Grid
open Q473Plus.Effect.Atlas

theorem detect_rows {n : ℕ} {σ A : Type} [NormedField A] [IsUltrametricDist A]
    {b : Fin n → Fin n → Fin n → Formula ℤ σ} {f : Fin n → Formula ℤ σ}
    {ev : MvPolynomial σ ℤ →+* A}
    {x : Fin (3*n) → A} {P : Fin (3*n) → Fin (3*n) → A}
    {Q : Fin (3*n) → Fin n → A} {u : Fin 3 → A} {r : ℝ}
    (hr : 0 < r) (hlt : r < 1) (hu : ∀ i, ‖u i‖ ≤ r⁻¹)
    (he : (bracketTensor b f).equations ev 1
      (fun z => ‖z‖ ≤ r^10 ∧ ‖z‖ ≤ r^4) x P Q u) :
    ∃ t : Fin 3, r ≤ ‖∑ i, ev (poly id (f i)) * x (pos3 t i)‖ := by
  by_contra! h
  have small (S : Finset (Fin 3)) :
      ‖∑ t ∈ S, ∑ i, ev (poly id ((bracketTensor b f).φ t i)) * x i * u t‖ < 1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert t S ht ih =>
      rw [Finset.sum_insert ht]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ih)
      rw [← Finset.sum_mul, detection_row, norm_mul]
      refine (mul_le_mul_of_nonneg_left (hu t) (norm_nonneg _)).trans_lt ?_
      rw [← div_eq_mul_inv, div_lt_iff₀ hr, one_mul]
      exact h t
  have herr := he.2.2.2.trans_lt (pow_lt_one₀ hr.le hlt (by decide : (4 : ℕ) ≠ 0))
  rw [one_pow] at herr
  have neg : ∀ z : A, ‖z‖ < 1 → ‖-z‖ < 1 := fun z hz => by rwa [norm_neg]
  have hbad := (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    (max_lt (small Finset.univ) (neg _ herr))
  rw [← sub_eq_add_neg, sub_sub_cancel, norm_one] at hbad
  exact (lt_irrefl _) hbad

end Q473Plus.Lie.Grid
