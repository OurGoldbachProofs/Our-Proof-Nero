import Q484.Local.Factorial

namespace Q484.HeightGrid
open PowerSeries

variable {K : Type*} [NormedField K]

/-- Unnormalised derivatives of the three coordinates along z. -/
structure HJet (x y b : ℕ → K) (g₂ : K) : Prop where
  dx : ∀ n, x (n+1) = y n
  dy : ∀ n, y (n+1) =
    6 * (∑ i ∈ Finset.range (n+1), (n.choose i : K) * (x i * x (n-i))) -
      (if n = 0 then g₂ / 2 else 0)
  db : ∀ n, b (n+1) = x n

noncomputable def hJetKernel (x : ℕ → K) (b : K) : PowerSeries K :=
  PowerSeries.mk fun n => match n with
    | 0 => 0
    | 1 => -b
    | m+2 => -(x m / ((m+2).factorial : K))

@[simp] theorem hJetKernel_zero (x : ℕ → K) (b : K) :
    constantCoeff (hJetKernel x b) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, hJetKernel, coeff_mk]

theorem hJet_factorial (p : ℕ) [hp : Fact p.Prime] (L : Type*) [NormedField L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] (n : ℕ) :
    ((p : ℝ)⁻¹)^n ≤ ‖(n.factorial : L)‖ := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hn : (n.factorial : L) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h := Q484.Local.local_inverse_factorial_le p L n
  rw [norm_inv] at h
  rw [inv_pow]
  simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (norm_pos_iff.mpr hn)) h

variable [IsUltrametricDist K] {x y b : ℕ → K} {g₂ : K} {A r : ℝ}

theorem HJet.bound (jet : HJet x y b g₂) (hA : 1 ≤ A)
    (hx : ‖x 0‖ ≤ A) (hy : ‖y 0‖ ≤ A^2) (hb : ‖b 0‖ ≤ A)
    (hg : ‖g₂ / 2‖ ≤ A^3) (n : ℕ) :
    ‖x n‖ ≤ A^(n+1) ∧ ‖y n‖ ≤ A^(n+2) ∧ ‖b n‖ ≤ A^(n+1) := by
  have ha : 0 < A := lt_of_lt_of_le zero_lt_one hA
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa using And.intro hx (And.intro hy hb)
    | succ n =>
      rw [jet.dx, jet.db, jet.dy, sub_eq_add_neg]
      refine ⟨(ih n (by omega)).2.1, ?_, (ih n (by omega)).1.trans
        (pow_le_pow_right₀ hA (by omega))⟩
      apply (IsUltrametricDist.norm_add_le_max _ _).trans
      apply max_le
      · rw [norm_mul]
        have h6 : ‖(6 : K)‖ ≤ 1 := by
          simpa using IsUltrametricDist.norm_natCast_le_one K 6
        apply (mul_le_of_le_one_left (norm_nonneg _) h6).trans
        apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [norm_mul]
        apply (mul_le_of_le_one_left (norm_nonneg _)
          (IsUltrametricDist.norm_natCast_le_one K _)).trans
        rw [norm_mul]
        apply (mul_le_mul (ih i hi').1 (ih (n-i) (by omega)).1
          (norm_nonneg _) (by positivity)).trans
        rw [← pow_add]
        exact pow_le_pow_right₀ hA (by omega)
      · rw [norm_neg]
        split
        · exact hg.trans (pow_le_pow_right₀ hA (by omega))
        · rw [norm_zero]
          positivity

theorem hJet_div_bound (u : K) (n d : ℕ) (hA : 1 ≤ A)
    (hu : ‖u‖ ≤ A^(n+d)) (hr : 0 < r)
    (hfac : ∀ j : ℕ, r^j ≤ ‖(j.factorial : K)‖) :
    ‖u / (n.factorial : K)‖ ≤ A^d * (A/r)^n := by
  have ha : 0 < A := lt_of_lt_of_le zero_lt_one hA
  rw [norm_div, div_pow, ← mul_div_assoc, ← pow_add, add_comm d n]
  exact (div_le_div_of_nonneg_right hu (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (hfac n))

theorem HJet.taylor_bound (jet : HJet x y b g₂) (hA : 1 ≤ A)
    (hx : ‖x 0‖ ≤ A) (hy : ‖y 0‖ ≤ A^2) (hb : ‖b 0‖ ≤ A)
    (hg : ‖g₂ / 2‖ ≤ A^3) (hr : 0 < r)
    (hfac : ∀ j : ℕ, r^j ≤ ‖(j.factorial : K)‖) (n : ℕ) :
    ‖x n / (n.factorial : K)‖ ≤ A * (A/r)^n ∧
    ‖y n / (n.factorial : K)‖ ≤ A^2 * (A/r)^n ∧
    ‖b n / (n.factorial : K)‖ ≤ A * (A/r)^n := by
  obtain ⟨u,v,w⟩ := jet.bound hA hx hy hb hg n
  exact ⟨by simpa using hJet_div_bound _ n 1 hA u hr hfac,
    hJet_div_bound _ n 2 hA v hr hfac,
    by simpa using hJet_div_bound _ n 1 hA w hr hfac⟩

theorem hJetKernel_bound (jet : HJet x y b g₂) (hA : 1 ≤ A)
    (hx : ‖x 0‖ ≤ A) (hy : ‖y 0‖ ≤ A^2) (hb : ‖b 0‖ ≤ A)
    (hg : ‖g₂ / 2‖ ≤ A^3) (hr : 0 < r) (hr1 : r ≤ 1)
    (hfac : ∀ j : ℕ, r^j ≤ ‖(j.factorial : K)‖) (n : ℕ) :
    ‖coeff n (hJetKernel x (b 0))‖ ≤ (A/r)^n := by
  rw [hJetKernel, coeff_mk]
  match n with
  | 0 => simp
  | 1 =>
    simp only [norm_neg, pow_one]
    exact hb.trans ((le_div_iff₀ hr).mpr (mul_le_of_le_one_right (by linarith) hr1))
  | m+2 =>
    have hu := (jet.bound hA hx hy hb hg m).1
    have h := hJet_div_bound (x m) (m+2) 0 hA
      (hu.trans (pow_le_pow_right₀ hA (by omega))) hr hfac
    simpa using h

end Q484.HeightGrid
