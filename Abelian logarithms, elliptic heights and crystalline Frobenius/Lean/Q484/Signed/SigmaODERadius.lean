import Q484.Local.Factorial

namespace Q484.Signed
open PowerSeries

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem sigmaODE_sum {ι : Type*} (s : Finset ι) (u : ι → K)
    {r : ℝ} (hr : 0 ≤ r) (hu : ∀ i ∈ s, ‖u i‖ ≤ r) : ‖∑ i ∈ s, u i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hu i (by simp)) (ih fun j hj => hu j (by simp [hj])))

private theorem sigmaODE_mul (f g : PowerSeries K) (n : ℕ) {B : ℝ} (hB : 0 < B)
    (hf : ∀ i ≤ n, ‖(i.factorial : K) * coeff i f‖ ≤ B ^ i)
    (hg : ∀ i ≤ n, ‖(i.factorial : K) * coeff i g‖ ≤ B ^ i) :
    ‖(n.factorial : K) * coeff n (f * g)‖ ≤ B ^ n := by
  rw [coeff_mul, Finset.mul_sum]
  apply sigmaODE_sum _ _ (by positivity)
  rintro ⟨i,j⟩ hij
  have h : i + j = n := by simpa using hij
  subst n
  have e : ((i+j).factorial : K) =
      ((i+j).choose j : K) * i.factorial * j.factorial := by
    simpa only [Nat.cast_mul] using congrArg (fun m : ℕ => (m : K))
      (Nat.add_choose_mul_factorial_mul_factorial i j).symm
  rw [e, show ((i+j).choose j : K) * i.factorial * j.factorial *
      (coeff i f * coeff j g) = ((i+j).choose j : K) *
      ((i.factorial * coeff i f) * (j.factorial * coeff j g)) by ring,
      norm_mul, norm_mul, pow_add]
  exact (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_natCast_le_one K _)
    (by positivity)).trans (by rw [one_mul]; exact mul_le_mul (hf i (by omega)) (hg j (by omega)) (by positivity) (by positivity))


private theorem sigmaODE_step (f t w : PowerSeries K) (a b c d : K)
    (h : derivative f = C d + C a * (t*t) + C b * (t*w) + C c * (w*w))
    (n : ℕ) {B : ℝ} (hB : 0 < B) (hb : ‖d‖ + ‖a‖ + ‖b‖ + ‖c‖ ≤ B)
    (ht : ∀ i ≤ n, ‖(i.factorial : K) * coeff i t‖ ≤ B ^ i)
    (hw : ∀ i ≤ n, ‖(i.factorial : K) * coeff i w‖ ≤ B ^ i) :
    ‖((n+1).factorial : K) * coeff (n+1) f‖ ≤ B ^ (n+1) := by
  have he : ((n+1).factorial : K) * coeff (n+1) f =
      (n.factorial : K) * coeff n (derivative f) := by
    rw [coeff_derivative, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    ring
  have hc : ‖(n.factorial : K) * coeff n (C d)‖ ≤ ‖d‖ * B ^ n := by
    cases n <;> simp [coeff_C, mul_nonneg (norm_nonneg _) (pow_nonneg hB.le _)]
  have aux (x : K) (y : K) (hy : ‖(n.factorial : K) * y‖ ≤ B ^ n) :
      ‖(n.factorial : K) * (x * y)‖ ≤ ‖x‖ * B ^ n := by
    rw [mul_left_comm, norm_mul]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  rw [he, h, map_add, map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
    mul_add, mul_add, mul_add, pow_succ']
  refine (norm_add_le _ _).trans (le_trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hc (aux a _ (sigmaODE_mul t t n hB ht ht))))
      (aux b _ (sigmaODE_mul t w n hB ht hw))))
    (aux c _ (sigmaODE_mul w w n hB hw hw))) ?_)
  simpa only [add_mul] using mul_le_mul_of_nonneg_right hb (pow_nonneg hB.le n)

theorem sigma_ode_radius (p : ℕ) [hp : Fact p.Prime] [CharZero K] [NormedAlgebra ℚ_[p] K]
    (a₂ a₄ a₆ : K) (t w : PowerSeries K)
    (ht0 : constantCoeff t = 0) (hw0 : constantCoeff w = 0)
    (ht : derivative t = 1 - C a₂ * t ^ 2 - 2 * C a₄ * t * w - 3 * C a₆ * w ^ 2)
    (hw : derivative w = 3 * t ^ 2 + 2 * C a₂ * t * w + C a₄ * w ^ 2) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ n, ‖coeff n t‖ ≤ A * B ^ n ∧
      ‖coeff n w‖ ≤ A * B ^ n := by
  let B := 1 + (‖(1 : K)‖ + ‖-a₂‖ + ‖-2*a₄‖ + ‖-3*a₆‖) +
    (‖(0 : K)‖ + ‖(3 : K)‖ + ‖2*a₂‖ + ‖a₄‖)
  have hB : 0 < B := by unfold B; positivity
  have h (n : ℕ) : ‖(n.factorial : K) * coeff n t‖ ≤ B ^ n ∧
      ‖(n.factorial : K) * coeff n w‖ ≤ B ^ n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simp [coeff_zero_eq_constantCoeff, ht0, hw0]
      | succ n =>
        constructor
        · apply sigmaODE_step t t w (-a₂) (-2*a₄) (-3*a₆) 1 _ n hB _
            (fun i hi => (ih i (by omega)).1) (fun i hi => (ih i (by omega)).2)
          all_goals first | (rw [ht]; simp only [map_one, map_mul, map_neg, map_ofNat]; ring)
                          | (unfold B; linarith [norm_nonneg (0 : K), norm_nonneg (3 : K),
                              norm_nonneg (2*a₂), norm_nonneg a₄])
        · apply sigmaODE_step w t w 3 (2*a₂) a₄ 0 _ n hB _
            (fun i hi => (ih i (by omega)).1) (fun i hi => (ih i (by omega)).2)
          all_goals first | (rw [hw]; simp only [map_zero, map_mul, map_ofNat]; ring)
                          | (unfold B; linarith [norm_nonneg (1 : K), norm_nonneg (-a₂),
                              norm_nonneg (-2*a₄), norm_nonneg (-3*a₆)])
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  refine ⟨1, p * B, one_pos, by positivity, fun n => ?_⟩
  have aux (x : K) (hx : ‖(n.factorial : K) * x‖ ≤ B ^ n) :
      ‖x‖ ≤ 1 * ((p : ℝ) * B) ^ n := by
    have hn : (n.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have he := mul_le_mul (Q484.Local.local_inverse_factorial_le p K n) hx
      (norm_nonneg _) (by positivity)
    rw [← norm_mul, ← mul_assoc, inv_mul_cancel₀ hn, one_mul, ← mul_pow] at he
    simpa using he
  exact ⟨aux _ (h n).1, aux _ (h n).2⟩

end Q484.Signed
