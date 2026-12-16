import Mathlib

namespace Q484.Crystal
variable {A : Type*}

theorem trace_transport_pow_cancel [Monoid A] {D B : A} (h : D * B = 1) (n : ℕ) :
    D^n * B^n = 1 := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_mul]
  | succ n ih =>
    rw [pow_succ D,pow_succ' B,mul_assoc (D^n) D,← mul_assoc D B,h,one_mul,ih]

theorem trace_transport_normalized_eq [Ring A] {D B T P E R : A} {n : ℕ}
    (h : D * B = 1) (eq : T = P * B^n * R) :
    D^n * E - R = D^n * (E - T) + D^n * (P - 1) * B^n * R := by
  rw [eq,mul_sub,mul_sub,mul_one,sub_mul,sub_mul,
    ← mul_assoc (D^n) (P * B^n) R,← mul_assoc (D^n) P (B^n),
    trace_transport_pow_cancel h n,one_mul,sub_add_sub_cancel]

theorem trace_transport_normalized_step [Monoid A] {D B : A} (h : D * B = 1)
    (E : ℕ → A) (n : ℕ) (step : E (n+1) = B * E n) :
    D^(n+1) * E (n+1) = D^n * E n := by
  rw [pow_succ,step,mul_assoc (D^n) D,← mul_assoc D B,h,one_mul]

theorem trace_transport_normalized_stable [Monoid A] {D B : A} (h : D * B = 1)
    (E : ℕ → A) {N : ℕ} (step : ∀ n ≥ N, E (n+1) = B * E n)
    {n : ℕ} (hn : N ≤ n) : D^n * E n = D^N * E N := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact (trace_transport_normalized_step h E n (step n hn)).trans ih

end Q484.Crystal
