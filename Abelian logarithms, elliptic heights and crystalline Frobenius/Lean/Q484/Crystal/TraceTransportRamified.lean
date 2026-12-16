import Mathlib

namespace Q484.Crystal

def traceTransportBall (K : Type*) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := fun {x} hx => by change ‖-x‖ ≤ 1; rw [norm_neg]; exact hx
  add_mem' := fun {x y} hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  mul_mem' := fun {x y} hx hy => by
    change ‖x*y‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg x) hy).trans hx

variable {K σ : Type*} [NormedField K]

theorem trace_transport_ramified_norm (t : K) (p b : ℝ) (hp : 1 < p) (hb : 0 < b)
    (ht : ‖t‖ ≤ p ^ (-b)) (q n : ℕ) :
    ‖t^(q^n)‖ ≤ (1/p)^⌊b*(q : ℝ)^n⌋₊ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hf := Nat.floor_le (show 0 ≤ b * (q : ℝ)^n by positivity)
  rw [norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) ht (q^n)).trans ?_
  rw [Real.rpow_neg hp0.le,inv_pow,← Real.rpow_mul_natCast hp0.le,
    Nat.cast_pow,one_div,inv_pow]
  rw [← one_div,← one_div (p ^ ⌊b*(q : ℝ)^n⌋₊)]
  apply one_div_le_one_div_of_le (by positivity)
  exact (Real.rpow_natCast p _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hp.le hf)

theorem trace_transport_ramified (O : Subring K) (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)
    (π t : O) (p b : ℝ) (hp : 1 < p) (hb : 0 < b)
    (hπ : ‖(π : K)‖ = 1/p) (ht : ‖(t : K)‖ ≤ p ^ (-b)) (q n : ℕ) :
    t^(q^n) ∈ Ideal.span ({π^⌊b*(q : ℝ)^n⌋₊} : Set O) := by
  have hpos : 0 < ‖(π : K)‖ := by rw [hπ]; exact one_div_pos.mpr (zero_lt_one.trans hp)
  have hn := pow_pos hpos ⌊b*(q : ℝ)^n⌋₊
  rw [← norm_pow] at hn
  have hm : (t : K)^(q^n) / (π : K)^⌊b*(q : ℝ)^n⌋₊ ∈ O := by
    rw [hO,norm_div,div_le_one hn,norm_pow (π : K),hπ]
    exact trace_transport_ramified_norm _ p b hp hb ht q n
  apply Ideal.mem_span_singleton.mpr
  refine ⟨⟨_,hm⟩,?_⟩
  apply Subtype.ext
  change (t : K)^(q^n) = (π : K)^⌊b*(q : ℝ)^n⌋₊ *
    ((t : K)^(q^n) / (π : K)^⌊b*(q : ℝ)^n⌋₊)
  rw [mul_comm, div_mul_cancel₀ _ (norm_pos_iff.mp hn)]

theorem trace_transport_ramified_zero (O : Subring K) (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)
    (π : O) (t : σ → O) (p b : ℝ) (hp : 1 < p) (hb : 0 < b)
    (hπ : ‖(π : K)‖ = 1/p) (ht : ∀ i, ‖(t i : K)‖ ≤ p ^ (-b)) (q n : ℕ) :
    ∀ i, Ideal.Quotient.mk (Ideal.span ({π^⌊b*(q : ℝ)^n⌋₊} : Set O)) ((t i)^(q^n)) = 0 :=
  fun i => Ideal.Quotient.eq_zero_iff_mem.mpr
    (trace_transport_ramified O hO π (t i) p b hp hb hπ (ht i) q n)

end Q484.Crystal

