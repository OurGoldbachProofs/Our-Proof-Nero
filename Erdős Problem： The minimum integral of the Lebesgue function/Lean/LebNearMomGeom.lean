import Mathlib
namespace Leb
open Finset
private theorem even_geometric {z : ℂ} (hz : ‖z‖ < 1) (q : ℂ) :
    HasSum (fun k : ℕ => q * z^(2*k+2)) ((q / (1-z) + q / (1+z))/2-q) := by
  have a : 1 - z ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hz)
  have b : 1 + z ≠ 0 := by
    intro h
    have h' : z = -1 := by linear_combination h
    simp [h'] at hz
  have h2 : ‖z^2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by decide)
  have e : (q / (1-z) + q / (1+z))/2-q = q * z^2 * (1-z^2)⁻¹ := by
    rw [show 1-z^2 = (1-z)*(1+z) by ring]
    field_simp
    <;> ring
  rw [e]
  apply ((hasSum_geometric_of_norm_lt_one h2).mul_left (q*z^2)).congr_fun
  intro k
  rw [pow_add, pow_mul]
  ring

variable {ι : Type} [Fintype ι]
theorem even_fraction_series (u q : ι → ℂ) (hu : ∀ j, ‖u j‖ = 1)
    (c b : ℂ) {s : ℂ} (hs : ‖s‖ < 1) :
    HasSum (fun k : ℕ => (c * ∑ j, q j * u j^(2*k+2)) * s^(2*k+2))
      (((b + c * ∑ j, q j / (1-u j*s)) + (b + c * ∑ j, q j / (1-u j*(-s))))/2 -
       (b + c * ∑ j, q j)) := by
  have h := hasSum_sum (s := univ) fun j _ => even_geometric
    (z := u j * s) (by simpa [norm_mul,hu] using hs) (q j)
  have e := h.mul_left c
  simp only [sum_sub_distrib, ← sum_div, sum_add_distrib] at e
  convert e using 1
  · funext k
    simp only [mul_pow, mul_assoc, sum_mul]
  · simp only [mul_neg, sub_neg_eq_add]
    ring

theorem fraction_series (u q : ι → ℂ) (hu : ∀ j, ‖u j‖ = 1)
    (c b : ℂ) {s : ℂ} (hs : ‖s‖ < 1) :
    HasSum (fun k : ℕ => ((if k = 0 then b else 0) + c * ∑ j, q j * u j^k) * s^k)
      (b + c * ∑ j, q j / (1-u j*s)) := by
  have h := hasSum_sum (s := univ) fun j _ =>
    (hasSum_geometric_of_norm_lt_one (ξ := u j * s)
      (by simpa [norm_mul,hu] using hs)).mul_left (q j)
  simp only [div_eq_mul_inv]
  apply ((hasSum_ite_eq (0:ℕ) b).add (h.mul_left c)).congr_fun
  intro k
  by_cases hk : k = 0
  · simp [hk]
  · simp [hk, mul_pow, mul_assoc, sum_mul]
#print axioms even_fraction_series
#print axioms fraction_series
end Leb
