import Mathlib

namespace Q484.Criterion

open Polynomial

/-- A common linear functional on the shifted Laurent entries. The nodes
are prescribed, so the same specializing chains can be used in every entry. -/
theorem modelFunctional {d : ℕ} (v : Fin (d + 1) → ℂ) (hv : Function.Injective v)
    (F : ℂ[X] →ₗ[ℂ] ℂ) (f : ℂ[X]) (hf : f.natDegree ≤ d) :
    F f = ∑ i, F (Lagrange.basis Finset.univ v i) * f.eval (v i) := by
  have hlt : f.degree < (Finset.univ : Finset (Fin (d + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hf)
  have he := congrArg F (Lagrange.eq_interpolate hv.injOn hlt)
  have left (a : ℂ) (b : ℂ[X]) : F (C a * b) = F b * a := by
    rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm]
  have right (a : ℂ) (b : ℂ[X]) : F (b * C a) = F b * a := by
    rw [mul_comm b, left]
  simpa only [Lagrange.interpolate_apply, map_sum, left, right] using he

/-- Lines 4795–4808. The polynomial array is the rounded Laurent array
multiplied by X^shift. The first parameter is the radix and the second
is the degeneration parameter. Its zero specialization gives the chain
at the chosen radix. The conclusion has the decomposition shape of modelBound. -/
theorem modelDecomposition {J L : Type*} [Fintype L] {d : ℕ}
    (v : Fin (d + 1) → ℂ) (hv : Function.Injective v)
    (hn : ∀ i, v i ≠ 0) (F : ℂ[X] →ₗ[ℂ] ℂ) (shift t : ℕ)
    (f : (Fin t → J) → ℂ[X]) (hf : ∀ x, (f x).natDegree ≤ d)
    (a : ℂ → L → ℂ) (T : ℂ → L → J → ℂ)
    (p : Fin (d + 1) × L → (Fin t → J) → ℂ[X])
    (he : ∀ z : ℂ, z ≠ 0 → ∀ x : Fin t → J,
      (f x).eval z = z ^ shift * ∑ l, a z l * ∏ j, T z l (x j))
    (hz : ∀ i l x, (p (i, l) x).eval 0 = ∏ j, T (v i) l (x j)) :
    (fun x => F (f x)) =
      ∑ k : Fin (d + 1) × L,
        (F (Lagrange.basis Finset.univ v k.1) * v k.1 ^ shift * a (v k.1) k.2) •
          (fun x => (p k x).eval 0) := by
  funext x
  rw [modelFunctional v hv F (f x) (hf x), Fintype.sum_prod_type]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [he _ (hn i) x, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [hz]
  ring

end Q484.Criterion
