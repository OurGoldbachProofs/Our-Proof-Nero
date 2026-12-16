import Q484.Arch.FourierTail

namespace Q484.Arch

theorem fourierJet_summable {d L H J B q : ℕ} {K C : ℝ}
    (hl : 0 < L) (ha : 1 ≤ K) (hc : 0 ≤ C) (cut : 8 * C ≤ L)
    (cost : (2 : ℝ) ^ H * (K * (2 * L)) ^ J * (4 * (L : ℝ) + 1) ^ d ≤ 2 ^ B)
    (hb : B ≤ q) (hd : J + d < q)
    (c : (Fin d → ℤ) → ℂ) (z : (Fin d → ℤ) → Fin d → ℂ)
    (hz : ∀ u i, ‖z u i‖ ≤ K * (shellRadius u : ℝ))
    (hdec : ∀ u, 0 < shellRadius u →
      ‖c u‖ ≤ (2 : ℝ) ^ H * (C / (shellRadius u : ℝ)) ^ q)
    (k : Fin d → ℕ) (hk : (∑ i, k i) ≤ J) :
    Summable (fun u => ‖c u * ∏ i, z u i ^ k i / ((k i).factorial : ℂ)‖) := by
  let a := fun u => ‖c u * ∏ i, z u i ^ k i / ((k i).factorial : ℂ)‖
  let b := fun h => ∑ u ∈ freqShell d L h,
    shellJet H J K u * (C / (shellRadius u : ℝ)) ^ q
  have hK := zero_le_one.trans ha
  have ht := freqShell_tail d L H J B q hK hc cut cost hb hd
  have hn (h : ℕ) : 0 ≤ b h :=
    Finset.sum_nonneg fun u _ => by unfold shellJet; positivity
  have hs (n : ℕ) : ∑ u ∈ retainedModes d (2 ^ n * L), a u ≤
      (∑ u ∈ retainedModes d L, a u) + ∑ h ∈ Finset.range n, b h := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he := congrArg Complex.re (retained_sum_split L n (fun u => (a u : ℂ)))
      simp only [Complex.re_sum, Complex.ofReal_re, Complex.add_re] at he
      rw [he, Finset.sum_range_succ, ← add_assoc]
      refine add_le_add ih (Finset.sum_le_sum ?_)
      intro u hu
      have hp : 0 < shellRadius u :=
        lt_of_le_of_lt (Nat.zero_le _) (mem_freqShell.mp hu).1
      unfold a
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right (hdec u hp) (norm_nonneg _)).trans ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (shellJet_coeff hu ha _ (hz u) _ hk) (by positivity)
  suffices h : ∀ s : Finset (Fin d → ℤ), ∑ u ∈ s, a u ≤
      (∑ u ∈ retainedModes d L, a u) + (1 / 2 : ℝ) ^ q from
    summable_of_sum_le (fun u => norm_nonneg _) h
  intro s
  obtain ⟨n, hn'⟩ := ((retained_tendsto d L hl).eventually
    (Filter.eventually_ge_atTop s)).exists
  refine le_trans ?_ ((hs n).trans
    (add_le_add le_rfl ((ht.1.sum_le_tsum _ (fun i _ => hn i)).trans ht.2)))
  exact Finset.sum_le_sum_of_subset_of_nonneg hn' (fun u _ _ => norm_nonneg _)

theorem fourierPower_summable {d L H J B q : ℕ} {K C : ℝ}
    (hl : 0 < L) (ha : 1 ≤ K) (hc : 0 ≤ C) (cut : 8 * C ≤ L)
    (cost : (2 : ℝ) ^ H * (K * (2 * L)) ^ J * (4 * (L : ℝ) + 1) ^ d ≤ 2 ^ B)
    (hb : B ≤ q) (hd : J + d < q)
    (c : (Fin d → ℤ) → ℂ) (z : (Fin d → ℤ) → Fin d → ℂ)
    (hz : ∀ u i, ‖z u i‖ ≤ K * (shellRadius u : ℝ))
    (hdec : ∀ u, 0 < shellRadius u →
      ‖c u‖ ≤ (2 : ℝ) ^ H * (C / (shellRadius u : ℝ)) ^ q)
    (k : Fin d → ℕ) (hk : (∑ i, k i) ≤ J) :
    Summable (fun u => ‖c u * ∏ i, z u i ^ k i‖) := by
  refine ((fourierJet_summable hl ha hc cut cost hb hd c z hz hdec k hk).mul_right
    ‖∏ i, ((k i).factorial : ℂ)‖).congr ?_
  intro u
  rw [← norm_mul, mul_assoc, ← Finset.prod_mul_distrib]
  simp [div_mul_cancel₀, Nat.factorial_ne_zero]

end Q484.Arch
