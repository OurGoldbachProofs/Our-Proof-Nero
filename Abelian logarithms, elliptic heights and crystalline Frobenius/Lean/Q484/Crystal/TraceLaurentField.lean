import Q484.Crystal.TraceLaurent

namespace Q484.Crystal
variable {L : Type*} [Field L] (K : Subfield L)

theorem trace_laurent_mul_mem {X Y : LaurentSeries L}
    (hx : ∀ n, X.coeff n ∈ K) (hy : ∀ n, Y.coeff n ∈ K) (n : ℤ) :
    (X*Y).coeff n ∈ K := by
  rw [HahnSeries.coeff_mul]
  exact K.sum_mem fun i _ => K.mul_mem (hx i.1) (hy i.2)

theorem trace_laurent_pow_mem {X : LaurentSeries L}
    (hx : ∀ n, X.coeff n ∈ K) (m : ℕ) (n : ℤ) : (X^m).coeff n ∈ K := by
  induction m generalizing n with
  | zero =>
    rw [pow_zero, HahnSeries.coeff_one]
    split
    · exact K.one_mem
    · exact K.zero_mem
  | succ m ih =>
    rw [pow_succ]
    exact trace_laurent_mul_mem K ih hx n

variable (X Y : LaurentSeries L) (hx : ∀ n, X.coeff n ∈ K) (hy : ∀ n, Y.coeff n ∈ K)
include hx hy

theorem trace_laurent_rhs_mem (n : ℤ) : (X^3-Y^2).coeff n ∈ K := by
  rw [HahnSeries.coeff_sub]
  exact K.sub_mem (trace_laurent_pow_mem K hx 3 n) (trace_laurent_pow_mem K hy 2 n)

theorem trace_laurent_vector_mem (n : ℤ) (j : Fin 5) :
    (![X*Y,-X^2,Y,-X,-1] j).coeff n ∈ K := by
  fin_cases j
  · exact trace_laurent_mul_mem K hx hy n
  · exact K.neg_mem (trace_laurent_pow_mem K hx 2 n)
  · exact hy n
  · exact K.neg_mem (hx n)
  · have h := trace_laurent_pow_mem K hx 0 n
    rw [pow_zero] at h
    exact K.neg_mem h

theorem trace_jet_rhs_mem (i : Fin 5) : jet i (X^3-Y^2) ∈ K :=
  trace_laurent_rhs_mem K X Y hx hy (jetDegree i)

theorem trace_jet_vector_mem (i j : Fin 5) : jet i (![X*Y,-X^2,Y,-X,-1] j) ∈ K :=
  trace_laurent_vector_mem K X Y hx hy (jetDegree i) j

end Q484.Crystal
