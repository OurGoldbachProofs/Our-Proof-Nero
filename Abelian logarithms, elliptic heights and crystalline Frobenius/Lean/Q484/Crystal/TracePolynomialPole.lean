import Mathlib

namespace Q484.Crystal
open Polynomial

variable {L U : Type*} [Field L] [Field U] [Algebra L U]
    (f : U →ₐ[L] LaurentSeries L) (R : Subalgebra L U)

theorem trace_pole_step (t : U) (ht : t ∈ R) (ot : (f t).order = -1)
    (x : U) (hx : x ∈ R) (n : ℕ) (ox : -((n+1 : ℕ) : ℤ) ≤ (f x).order) :
    ∃ (a : L) (y : U), y ∈ R ∧ -(n : ℤ) ≤ (f y).order ∧
      x = algebraMap L U a * t^(n+1) + y := by
  have nt : f t ≠ 0 := by
    intro h
    rw [h, HahnSeries.order_zero] at ot
    omega
  have op : ((f t)^(n+1)).order = -((n+1 : ℕ) : ℤ) := by
    rw [HahnSeries.order_pow, ot, nsmul_eq_mul]
    ring
  have cp : ((f t)^(n+1)).coeff (-((n+1 : ℕ) : ℤ)) ≠ 0 := by
    rw [← op]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (pow_ne_zero _ nt)
  let a := (f x).coeff (-((n+1 : ℕ) : ℤ)) / ((f t)^(n+1)).coeff (-((n+1 : ℕ) : ℤ))
  refine ⟨a, x - algebraMap L U a * t^(n+1),
    R.sub_mem hx (R.mul_mem (R.algebraMap_mem a) (R.pow_mem ht _)), ?_,
    (add_sub_cancel _ _).symm⟩
  by_cases hz : f (x - algebraMap L U a * t^(n+1)) = 0
  · rw [hz, HahnSeries.order_zero]
    omega
  apply (HahnSeries.le_order_iff_forall hz).mpr
  intro i hi
  rw [map_sub, map_mul, map_pow, f.commutes, HahnSeries.coeff_sub,
    LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]
  by_cases he : i = -((n+1 : ℕ) : ℤ)
  · rw [he]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ cp).symm
  · rw [HahnSeries.coeff_eq_zero_of_lt_order (x := f x) (i := i) (by omega),
        HahnSeries.coeff_eq_zero_of_lt_order (x := (f t)^(n+1)) (i := i) (by omega),
        mul_zero, sub_zero]

variable (regular : ∀ u ∈ R, (∀ i : ℤ, i < 0 → (f u).coeff i = 0) →
    ∃ c : L, u = algebraMap L U c)
    (t : U) (ht : t ∈ R) (ot : (f t).order = -1) (x : U) (hx : x ∈ R)
include regular ht ot hx

theorem trace_polynomial_pole (n : ℕ) (ox : -(n : ℤ) ≤ (f x).order) :
    ∃ P : L[X], P.natDegree ≤ n ∧ aeval t P = x := by
  induction n generalizing x with
  | zero =>
    obtain ⟨c, hc⟩ := regular x hx fun i hi => HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    exact ⟨C c, by simp, by rw [aeval_C, hc]⟩
  | succ n ih =>
    obtain ⟨a,y,hy,oy,eq⟩ := trace_pole_step f R t ht ot x hx n ox
    obtain ⟨P,hP,eP⟩ := ih y hy oy
    refine ⟨C a * X^(n+1) + P, natDegree_add_le_of_degree_le
      (natDegree_C_mul_X_pow_le _ _) (Nat.le_succ_of_le hP), ?_⟩
    rw [map_add, map_mul, map_pow, aeval_C, aeval_X, eP, ← eq]

theorem trace_quadratic_pole (ox : -2 ≤ (f x).order) :
    ∃ a b c : L, x = algebraMap L U a * t^2 + algebraMap L U b * t + algebraMap L U c := by
  obtain ⟨a,y,hy,oy,eq⟩ := trace_pole_step f R t ht ot x hx 1 (by norm_num; exact ox)
  obtain ⟨b,z,hz,oz,ey⟩ := trace_pole_step f R t ht ot y hy 0 (by omega)
  obtain ⟨c,ez⟩ := regular z hz fun i hi => HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  refine ⟨a,b,c,?_⟩
  rw [eq, ey, ez]
  ring

theorem trace_cubic_pole (ox : -3 ≤ (f x).order) :
    ∃ a b c d : L, x = algebraMap L U a * t^3 + algebraMap L U b * t^2 +
      algebraMap L U c * t + algebraMap L U d := by
  obtain ⟨a,y,hy,oy,eq⟩ := trace_pole_step f R t ht ot x hx 2 (by norm_num; exact ox)
  obtain ⟨b,c,d,ey⟩ := trace_quadratic_pole f R regular t ht ot y hy (by omega)
  refine ⟨a,b,c,d,?_⟩
  rw [eq, ey]
  ring

end Q484.Crystal
