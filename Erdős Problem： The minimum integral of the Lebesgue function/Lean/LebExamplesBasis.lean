import LebBase
open Real MeasureTheory
open scoped Real BigOperators
noncomputable section
namespace Leb.Examples

theorem sum_basis {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : Function.Injective x) (y : ℝ) : ∑ j, basis x j y = 1 := by
  have h := congrArg (Polynomial.evalRingHom y)
    (Lagrange.sum_basis (s := Finset.univ) hx.injOn ⟨⟨0,hn⟩, Finset.mem_univ _⟩)
  rw [map_sum, map_one] at h
  simp_rw [Lagrange.basis, map_prod, Lagrange.basisDivisor, map_mul, map_sub] at h
  simpa [basis, div_eq_inv_mul] using h

theorem one_le_lebesgue {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : Function.Injective x) (y : ℝ) : 1 ≤ lebesgue x y := by
  have h := Finset.abs_sum_le_sum_abs (fun j => basis x j y) Finset.univ
  rw [sum_basis hn hx, abs_one] at h
  exact h

theorem continuous_fn {n : ℕ} (x : Fin n → ℝ) : Continuous (lebesgue x) := by
  unfold lebesgue basis
  apply continuous_finsetSum
  intro j _
  apply Continuous.abs
  apply continuous_finsetProd
  intro k _
  exact (continuous_id.sub continuous_const).div_const _

theorem two_le_integral {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : Function.Injective x) : 2 ≤ integral x := by
  have h := intervalIntegral.integral_mono_on (μ := volume) (show (-1 : ℝ) ≤ 1 by norm_num)
    (intervalIntegrable_const (c := (1 : ℝ))) ((continuous_fn x).intervalIntegrable _ _)
    (fun t _ => one_le_lebesgue hn hx t)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  norm_num at h
  exact h

def two (b : ℝ) : Fin 2 → ℝ := ![b, -b]
def three (b : ℝ) : Fin 3 → ℝ := ![b, 0, -b]

theorem good_two {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) : Good (two b) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [two] <;> linarith
  · intro j
    fin_cases j <;> norm_num [two, Set.mem_Icc] <;> constructor <;> linarith

theorem good_three {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) : Good (three b) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [three] <;> linarith
  · intro j
    fin_cases j <;> norm_num [three, Set.mem_Icc] <;> constructor <;> linarith

theorem two_basis {b : ℝ} (hb : 0 < b) (x : ℝ) :
    basis (two b) 0 x = (x+b)/(2*b) ∧ basis (two b) 1 x = (b-x)/(2*b) := by
  have hp : b - -b ≠ 0 := by linarith
  have hm : -b - b ≠ 0 := by linarith
  simp only [basis,
    show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
    show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide, Finset.prod_singleton]
  norm_num [two]
  constructor <;> (field_simp; ring)

theorem three_basis {b : ℝ} (hb : 0 < b) (x : ℝ) :
    basis (three b) 0 x = x*(x+b)/(2*b^2) ∧
    basis (three b) 1 x = 1-x^2/b^2 ∧
    basis (three b) 2 x = x*(x-b)/(2*b^2) := by
  have hp : b - -b ≠ 0 := by linarith
  have hm : -b - b ≠ 0 := by linarith
  simp only [basis,
    show (Finset.univ : Finset (Fin 3)).erase 0 = {1,2} by decide,
    show (Finset.univ : Finset (Fin 3)).erase 1 = {0,2} by decide,
    show (Finset.univ : Finset (Fin 3)).erase 2 = {0,1} by decide]
  norm_num [three]
  refine ⟨?_, ?_, ?_⟩ <;> (field_simp; ring)

theorem two_formula {b : ℝ} (hb : 0 < b) (x : ℝ) :
    lebesgue (two b) x = max 1 (|x|/b) := by
  obtain ⟨h0,h1⟩ := two_basis hb x
  rw [lebesgue, Fin.sum_univ_two, h0,h1,abs_div,abs_div,abs_of_pos (by positivity : 0 < 2*b)]
  rcases le_total |x| b with h | h
  · rw [max_eq_left ((div_le_iff₀ hb).mpr (by simpa using h))]
    rw [abs_of_nonneg (by linarith [(abs_le.mp h).1] : 0 ≤ x+b),
      abs_of_nonneg (by linarith [(abs_le.mp h).2] : 0 ≤ b-x)]
    field_simp; ring
  · rw [max_eq_right ((le_div_iff₀ hb).mpr (by simpa using h))]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx] at h ⊢
      rw [abs_of_nonneg (by linarith : 0 ≤ x+b),abs_of_nonpos (by linarith : b-x ≤ 0)]
      field_simp; ring
    · rw [abs_of_nonpos hx] at h ⊢
      rw [abs_of_nonpos (by linarith : x+b ≤ 0),abs_of_nonneg (by linarith : 0 ≤ b-x)]
      field_simp; ring

theorem three_formula {b : ℝ} (hb : 0 < b) (x : ℝ) :
    lebesgue (three b) x = |x|/b * max 1 (|x|/b) + |1-x^2/b^2| := by
  obtain ⟨h0,h1,h2⟩ := three_basis hb x
  obtain ⟨g0,g1⟩ := two_basis hb x
  rw [← two_formula hb, lebesgue, Fin.sum_univ_three, lebesgue, Fin.sum_univ_two,h0,h1,h2,g0,g1]
  simp only [abs_div, abs_mul, abs_of_pos hb, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [abs_sub_comm x b]
  field_simp; ring

#print axioms two_le_integral
#print axioms two_formula
#print axioms three_formula
end Leb.Examples
