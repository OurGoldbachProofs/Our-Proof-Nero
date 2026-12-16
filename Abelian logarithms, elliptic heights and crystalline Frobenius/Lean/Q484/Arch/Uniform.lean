import Q484.Arch.Frequency

namespace Q484.Arch

def retainedModes (d L : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d => Finset.Icc (-(L : ℤ)) (L : ℤ)

theorem retainedModes_mem {d L : ℕ} {u : Fin d → ℤ} :
    u ∈ retainedModes d L ↔ ∀ i, |u i| ≤ L := by
  simp only [retainedModes, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

theorem retained_mass {d L m H : ℕ} (hm : L ≤ m ^ 2)
    (c : (Fin d → ℤ) → ℂ) (hc : ∀ u, ‖c u‖ ≤ (2 : ℝ) ^ H) :
    (∑ u ∈ retainedModes d L, ‖c u‖) ≤ (2 * (m : ℝ) ^ 2 + 1) ^ d * 2 ^ H := by
  have hcard : (retainedModes d L).card ≤ (2 * m ^ 2 + 1) ^ d := by
    rw [retainedModes, Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    apply Nat.pow_le_pow_left
    omega
  refine (Finset.sum_le_sum (s := retainedModes d L) fun u _ => hc u).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-- L879. The accuracy-dependent cutoff disappears from both operator
bounds. The exceptional columns include all shifts leaving the label set,
where the true operator need not agree with the zero extension. -/
theorem retained_localization {α : Type*} [Fintype α] [DecidableEq α]
    {d N L R m H : ℕ} (ν : α → Fin d → ℕ) (hν : Function.Injective ν)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m ^ 2)
    (c : (Fin d → ℤ) → ℂ) (hc : ∀ u, ‖c u‖ ≤ (2 : ℝ) ^ H)
    (A : Matrix (α × (Fin d → Fin N)) (α × (Fin d → Fin N)) ℂ)
    (ha : ∀ x ∉ boxBad α d (axisBad N L R), ∀ y,
      A y x = (∑ u ∈ retainedModes d L, c u • modeMatrix (frequency ν) u) y x) :
    let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := α × (Fin d → Fin N))
    ∃ B : Matrix (α × (Fin d → Fin N)) (α × (Fin d → Fin N)) ℂ,
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → B x y = 0) ∧
      (A - B).rank * R ^ 40 ≤ 2 * d * Fintype.card (α × (Fin d → Fin N)) ∧
      ‖T B‖ ≤ (2 * (m : ℝ) ^ 2 + 1) ^ d * 2 ^ H ∧
      ‖T (A - B)‖ ≤ ‖T A‖ + (2 * (m : ℝ) ^ 2 + 1) ^ d * 2 ^ H := by
  intro T
  have h := frequency_norm ν hν L R (retainedModes d L) c A
  have hmass := retained_mass (d := d) hm c hc
  refine ⟨blockMask (frequencyBox L R)
    (∑ u ∈ retainedModes d L, c u • modeMatrix (frequency (N := N) ν) u), ?_,
    frequency_rank ν hν hl hr hn _ (fun _ hu => retainedModes_mem.mp hu) c A ha,
    h.1.trans hmass, h.2.trans (add_le_add le_rfl hmass)⟩
  intro x y hxy
  simp [blockMask, hxy]

end Q484.Arch
