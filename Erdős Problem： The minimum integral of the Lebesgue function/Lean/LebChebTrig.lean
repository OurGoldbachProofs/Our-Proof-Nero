import LebBase
open Real
namespace Leb

theorem cheb_sine_identity {n : ℕ} (hn : 1 ≤ n) :
    (∑ j : Fin n, sin (angle n j)) * sin (π / (2 * n)) = 1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have aux (k : ℕ) :
      (∑ j ∈ Finset.range k, sin (((j : ℝ) + 1/2) * π / n)) * sin (π / (2 * n)) =
      (1 - cos (k * π / n)) / 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih, Nat.cast_succ]
      have h₁ : (k : ℝ) * π / n = ((k : ℝ) + 1/2) * π / n - π / (2*n) := by ring
      have h₂ : ((k : ℝ)+1) * π / n = ((k : ℝ) + 1/2) * π / n + π / (2*n) := by ring
      rw [h₁, h₂, cos_sub, cos_add]
      ring
  have h := aux n
  rw [show (n:ℝ)*π/n = π by field_simp, cos_pi] at h
  norm_num at h
  unfold angle
  exact (Fin.sum_univ_eq_sum_range (fun j : ℕ => sin (((j : ℝ) + 1/2) * π / n)) n).symm ▸ h

theorem cheb_sine_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 1 ≤ n →
    |(∑ j : Fin n, sin (angle n j))/(n:ℝ) - 2/π| ≤ B/(n:ℝ)^2 := by
  refine ⟨π^2/24, by positivity, ?_⟩
  intro n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  let x := π / (2 * (n:ℝ))
  have hx : 0 < x := by unfold x; positivity
  let s := ∑ j : Fin n, sin (angle n j)
  have h : s * sin x = 1 := cheb_sine_identity hn
  have hs : |s| ≤ (n : ℝ) := by
    unfold s
    calc
      _ ≤ ∑ j : Fin n, |sin (angle n j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun _ _ => abs_sin_le_one _
      _ = _ := by simp
  have err : |x - sin x| ≤ x^3/6 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (sin_le hx.le))]
    linarith [sin_ge_sub_cube hx.le]
  change |s/(n:ℝ) - 2/π| ≤ _
  have he : s/(n:ℝ) - 2/π = s * (x - sin x) * (2/π) := by
    rw [mul_sub,h]
    unfold x
    field_simp
  rw [he, abs_mul, abs_mul, abs_of_pos (show 0 < 2/π by positivity)]
  calc
    _ ≤ (n:ℝ) * (x^3/6) * (2/π) := by gcongr
    _ = _ := by unfold x; field_simp; ring

#print axioms cheb_sine_bound
end Leb
