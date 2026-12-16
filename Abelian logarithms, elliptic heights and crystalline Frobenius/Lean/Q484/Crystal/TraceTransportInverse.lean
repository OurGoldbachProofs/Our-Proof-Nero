import Mathlib

namespace Q484.Crystal
open MvPowerSeries
variable {σ K : Type*} [NormedField K] [IsUltrametricDist K]
set_option maxHeartbeats 1200000

theorem trace_transport_mul_bound (A B : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (n : ℕ) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hA : ∀ i j (a : σ →₀ ℕ), a.degree ≤ n → ‖coeff a (A i j)‖ ≤ u)
    (hB : ∀ i j (b : σ →₀ ℕ), b.degree ≤ n → ‖coeff b (B i j)‖ ≤ v)
    (i j : Fin 2) (d : σ →₀ ℕ) (hd : d.degree ≤ n) :
    ‖coeff d ((A * B) i j)‖ ≤ u*v := by
  classical
  rw [Matrix.mul_apply,map_sum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hu hv)
  intro k _
  rw [coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hu hv)
  intro p hp
  have h : p.1.degree + p.2.degree ≤ n := by
    rw [← map_add,Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
    exact hd
  rw [norm_mul]
  exact mul_le_mul (hA i k p.1 (by omega)) (hB k j p.2 (by omega)) (norm_nonneg _) hu

theorem trace_transport_inverse (q : ℕ) (hq : 1 < q)
    (φ : MvPowerSeries σ K →+* MvPowerSeries σ K)
    (hφ : ∀ f d, coeff d (φ f) = 0 ∨ ∃ a, q • a = d ∧ coeff d (φ f) = coeff a f)
    (U R F : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (hU : ∀ i j d, ‖coeff d (U i j)‖ ≤ (q : ℝ))
    (h0 : ∀ i j, ‖coeff 0 (R i j)‖ ≤ 1)
    (hF : ∀ i j d, ‖coeff d (F i j)‖ ≤ 1)
    (eq : R = U * R.map φ * F) (i j : Fin 2) (d : σ →₀ ℕ) :
    ‖coeff d (R i j)‖ ≤ max 1 ((q : ℝ) * d.degree) := by
  generalize hd : d.degree = n
  induction n using Nat.strong_induction_on generalizing i j d with
  | ind n ih =>
    by_cases hn : n = 0
    · have hz : d.degree = 0 := hd.trans hn
      rw [Finsupp.degree_eq_zero_iff] at hz
      subst d
      exact (h0 i j).trans (le_max_left _ _)
    have hp : 0 < n := Nat.pos_of_ne_zero hn
    have hmap : ∀ k l (b : σ →₀ ℕ), b.degree ≤ n → ‖coeff b ((R.map φ) k l)‖ ≤ (n : ℝ) := by
      intro k l b hb
      change ‖coeff b (φ (R k l))‖ ≤ (n : ℝ)
      rcases hφ (R k l) b with hz | ⟨a,ha,he⟩
      · rw [hz,norm_zero]
        exact Nat.cast_nonneg _
      have hm : q * a.degree ≤ n := by
        rw [← ha,map_nsmul,smul_eq_mul] at hb
        exact hb
      have hlt : a.degree < n := by
        by_contra! hge
        have hlt := Nat.mul_lt_mul_of_pos_right hq hp
        rw [one_mul] at hlt
        exact hlt.not_ge ((Nat.mul_le_mul_left q hge).trans hm)
      rw [he]
      exact (ih a.degree hlt k l a rfl).trans
        (max_le (by exact_mod_cast (show 1 ≤ n from hp)) (by exact_mod_cast hm))
    have hleft := trace_transport_mul_bound U (R.map φ) n q n (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (fun k l a _ => hU k l a) hmap
    have h := trace_transport_mul_bound (U * R.map φ) F n ((q : ℝ) * n) 1
      (by positivity) zero_le_one hleft (fun k l a _ => hF k l a) i j d hd.le
    rw [mul_one,← eq] at h
    exact h.trans (le_max_right _ _)

end Q484.Crystal



