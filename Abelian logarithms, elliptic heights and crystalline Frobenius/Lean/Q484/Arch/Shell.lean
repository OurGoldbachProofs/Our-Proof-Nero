import Q484.Local.Fourier

namespace Q484.Arch

/- Q484_Heights_Frobenius.tex L870–880. C stands for C₀ q / η,
A bounds the size of the increment including the dimension factor. -/
def shellRadius {d : ℕ} (u : Fin d → ℤ) : ℕ :=
  Finset.univ.sup fun i => (u i).natAbs

def freqShell (d L h : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d =>
    Finset.Icc (-((2 ^ h * (2 * L) : ℕ) : ℤ)) ((2 ^ h * (2 * L) : ℕ) : ℤ)).filter
      fun u => 2 ^ h * L < shellRadius u

theorem mem_freqShell {d L h : ℕ} {u : Fin d → ℤ} :
    u ∈ freqShell d L h ↔
      2 ^ h * L < shellRadius u ∧ shellRadius u ≤ 2 ^ h * (2 * L) := by
  rw [freqShell, Finset.mem_filter, and_comm, Fintype.mem_piFinset]
  apply and_congr_right
  intro _
  simp only [shellRadius, Finset.sup_le_iff, Finset.mem_univ, true_implies,
    Finset.mem_Icc]
  exact forall_congr' fun i => by omega

theorem freqShell_cover {d L : ℕ} (hL : 0 < L) (u : Fin d → ℤ)
    (hu : L < shellRadius u) : ∃! h, u ∈ freqShell d L h := by
  have ex : ∃ h : ℕ, shellRadius u ≤ 2 ^ h * (2 * L) := by
    refine ⟨shellRadius u, (Nat.lt_two_pow_self (n := shellRadius u)).le.trans ?_⟩
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hl : 2 ^ Nat.find ex * L < shellRadius u := by
    cases he : Nat.find ex with
    | zero => simpa using hu
    | succ k =>
      have hmin : ¬shellRadius u ≤ 2 ^ k * (2 * L) :=
        Nat.find_min ex (show k < Nat.find ex by omega)
      rw [pow_succ, mul_assoc]
      exact lt_of_not_ge hmin
  refine ⟨Nat.find ex, mem_freqShell.mpr ⟨hl, Nat.find_spec ex⟩, ?_⟩
  intro k hk
  have hm := mem_freqShell.mp hk
  apply le_antisymm _ (Nat.find_min' ex hm.2)
  by_contra! hlt
  have hp : 2 ^ (Nat.find ex + 1) ≤ (2 : ℕ) ^ k :=
    Nat.pow_le_pow_right (by decide) hlt
  have hm' := Nat.mul_le_mul_right L hp
  rw [pow_succ, mul_assoc] at hm'
  exact (not_lt_of_ge ((Nat.find_spec ex).trans hm')) hm.1

theorem freqShell_card (d L h : ℕ) :
    (freqShell d L h).card ≤ (2 ^ h * (4 * L + 1)) ^ d := by
  unfold freqShell
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  apply Nat.pow_le_pow_left
  have hp : 0 < (2 : ℕ) ^ h := by positivity
  rw [Nat.mul_add, Nat.mul_one, show 2 ^ h * (4 * L) = 2 * (2 ^ h * (2 * L)) by ring]
  omega

noncomputable def shellJet {d : ℕ} (H J : ℕ) (A : ℝ) (u : Fin d → ℤ) : ℝ :=
  2 ^ H * (A * (shellRadius u : ℝ)) ^ J

/-- Normalized multivariate Taylor coefficient of the exponential of a
linear form. Its linear coefficients z include the frequency and increment. -/
theorem shellJet_coeff {d L h H J : ℕ} {u : Fin d → ℤ} (hu : u ∈ freqShell d L h)
    {A : ℝ} (ha : 1 ≤ A) (z : Fin d → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ A * (shellRadius u : ℝ)) (a : Fin d → ℕ)
    (hj : ∑ i, a i ≤ J) :
    (2 : ℝ) ^ H * ‖∏ i, z i ^ a i / ((a i).factorial : ℂ)‖ ≤ shellJet H J A u := by
  have hp : (1 : ℝ) ≤ (shellRadius u : ℝ) := by
    exact_mod_cast (show 1 ≤ shellRadius u from Nat.succ_le_of_lt
      (lt_of_le_of_lt (Nat.zero_le _) (mem_freqShell.mp hu).1))
  have hb : 1 ≤ A * (shellRadius u : ℝ) := one_le_mul_of_one_le_of_one_le ha hp
  unfold shellJet
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (pow_le_pow_right₀ hb hj)
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀
  · exact fun _ _ => norm_nonneg _
  intro i _
  rw [norm_div, norm_pow, Complex.norm_natCast]
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) (hz i) (a i))
  exact div_le_self (by positivity)
    (by exact_mod_cast (show 1 ≤ (a i).factorial from Nat.factorial_pos _))

theorem freqShell_jet_cost (d L h H J B : ℕ) {A : ℝ} (ha : 0 ≤ A)
    (cost : (2 : ℝ) ^ H * (A * (2 * L)) ^ J * (4 * (L : ℝ) + 1) ^ d ≤ 2 ^ B) :
    ∑ u ∈ freqShell d L h, shellJet H J A u ≤ (2 : ℝ) ^ (B + h * (J + d)) := by
  have hc : ((freqShell d L h).card : ℝ) ≤ ((2 : ℝ) ^ h * (4 * L + 1)) ^ d := by
    exact_mod_cast freqShell_card d L h
  calc
    _ ≤ ∑ _u ∈ freqShell d L h, (2 : ℝ) ^ H * (A * (2 ^ h * (2 * L))) ^ J := by
      apply Finset.sum_le_sum
      intro u hu
      have hr : (shellRadius u : ℝ) ≤ 2 ^ h * (2 * (L : ℝ)) := by
        exact_mod_cast (mem_freqShell.mp hu).2
      unfold shellJet
      gcongr
    _ ≤ ((2 : ℝ) ^ h * (4 * L + 1)) ^ d *
        (2 ^ H * (A * (2 ^ h * (2 * L))) ^ J) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ((2 : ℝ) ^ H * (A * (2 * L)) ^ J * (4 * (L : ℝ) + 1) ^ d) *
        2 ^ (h * (J + d)) := by
      rw [pow_mul, pow_add]
      simp only [mul_pow]
      ring
    _ ≤ _ := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right cost (by positivity)

theorem freqShell_tail (d L H J B q : ℕ) {A C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C)
    (cut : 8 * C ≤ L)
    (cost : (2 : ℝ) ^ H * (A * (2 * L)) ^ J * (4 * (L : ℝ) + 1) ^ d ≤ 2 ^ B)
    (hb : B ≤ q) (hd : J + d < q) :
    Summable (fun h => ∑ u ∈ freqShell d L h,
      shellJet H J A u * (C / (shellRadius u : ℝ)) ^ q) ∧
    (∑' h, ∑ u ∈ freqShell d L h,
      shellJet H J A u * (C / (shellRadius u : ℝ)) ^ q) ≤ (1 / 2 : ℝ) ^ q := by
  apply Q484.Local.fourier_dyadic_tail
  · intro h
    exact Finset.sum_nonneg fun u _ => by unfold shellJet; positivity
  intro h
  refine Q484.Local.fourier_shell_bound (freqShell d L h) (shellJet H J A)
    (fun u => C / (shellRadius u : ℝ)) q B (J + d) h hb hd
    (fun u _ => by unfold shellJet; positivity)
    (freqShell_jet_cost d L h H J B ha cost) ?_
  intro u hu
  have hr : (2 : ℝ) ^ h * L < (shellRadius u : ℝ) := by
    exact_mod_cast (mem_freqShell.mp hu).1
  have hp : 0 < (shellRadius u : ℝ) := lt_of_le_of_lt (by positivity) hr
  refine ⟨by positivity, (div_le_div_iff₀ hp (by positivity)).mpr ?_⟩
  rw [one_mul, pow_add]
  calc
    _ = (2 : ℝ) ^ h * (8 * C) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left cut (by positivity)).trans hr.le

end Q484.Arch
