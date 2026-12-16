import Q484.Stopping.Budget
import Q484.Stopping.Fourier
import Q484.Stopping.JetMatrix

namespace Q484.Stopping

variable {G C κ : Type*} [Group G] [Fintype G] [DecidableEq C] {m : ℕ}

/-- The Fourier and confluent interpolation factors give an explicit inverse
on the left after enumerating each fibre by Fin m. -/
theorem blocks_left_inverse (χ : C → G →* ℂˣ) (x : C → Fin m → ℂ)
    (hχ : Function.Injective χ) (hx : ∀ c, Function.Injective (x c)) :
    fourierJetInv χ (fun c => jetBlockInverse (x c)) *
      fourierJet χ (fun c => jetBlock (x c)) = 1 :=
  fourierJet_leftInverse χ _ _ hχ (fun c => jetBlock_left_inverse (x c) (hx c))

/-- Quantitative inverse in one row. The fine-scale loss is paid once
per label, independently of the number of nodes of that label. -/
theorem blocks_inverse_entry (χ : C → G →* ℂˣ) (x : C → Fin m → ℂ)
    (c : C) (g : G) (i j : Fin m)
    (labels : Finset κ) (label : Fin m → κ)
    (u : ℂ) (M A B R H : ℝ)
    (hχ : ‖(χ c g : ℂ)‖ = 1)
    (hm : (m : ℝ) ≤ Real.exp M) (hM : 0 ≤ M)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hr : 1 + R ≤ Real.exp H) (ht : labels.card * B ≤ m * M)
    (hn : ∀ a, ‖x c a‖ ≤ R) (hl : ∀ a, label a ∈ labels)
    (hu : 2 * Real.exp (-A) ≤ ‖u‖)
    (hfreq : ∀ a b, label a = label b → a ≠ b →
      ∃ d : ℤ, d ≠ 0 ∧ x c a - x c b = u * d)
    (hmin : ∀ a, a ≠ i → Real.exp (-B) ≤ ‖x c i - x c a‖) :
    ‖fourierJetInv χ (fun c => jetBlockInverse (x c)) (c,i) (g,j)‖ ≤
      Real.exp (m * (2 * M + A + H)) := by
  let s := Finset.univ.erase i
  have hd : s.card ≤ m := by
    simpa using (Finset.card_le_univ s)
  have hk := conditioned_coeff s labels label (x c) (x c i) u A B R hA hB hR
    (fun a _ => hn a) (fun a _ => hl a) hu (fun a _ b _ => hfreq a b)
    (fun a ha => hmin a (Finset.mem_erase.mp ha).1) j.val
  have hb : ‖jetBlockInverse (x c) i j‖ ≤ Real.exp (m * (2 * M + A + H)) :=
    hk.trans (jet_entry_budget m j.val s.card labels.card M A B R H
      j.isLt.le hd hm hM hA hH hR hr ht)
  simp only [fourierJetInv, Matrix.of_apply, norm_mul, norm_inv, Complex.norm_natCast,
    hχ, inv_one, mul_one]
  have hc : (1 : ℝ) ≤ Fintype.card G := by
    exact_mod_cast (show 1 ≤ Fintype.card G from Fintype.card_pos)
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hc)).trans hb

theorem blocks_forward_entry (χ : C → G →* ℂˣ) (x : C → Fin m → ℂ)
    (c : C) (g : G) (i j : Fin m) (H : ℝ) (hH : 0 ≤ H)
    (hχ : ‖(χ c g : ℂ)‖ = 1) (hn : ‖x c j‖ ≤ Real.exp H) :
    ‖fourierJet χ (fun c => jetBlock (x c)) (g,i) (c,j)‖ ≤
      Real.exp (m * H) := by
  simp only [fourierJet, jetBlock, Matrix.of_apply, norm_mul, hχ, one_mul,
    norm_div, norm_pow, Complex.norm_natCast]
  have hf : (1 : ℝ) ≤ i.val.factorial := by
    exact_mod_cast (show 1 ≤ i.val.factorial from Nat.factorial_pos _)
  refine (div_le_self (by positivity) hf).trans ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) hn i.val).trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) hH)

end Q484.Stopping
