import Q484.FourierCut.Summable
import Q484.FourierCut.Phase

namespace Q484.FourierCut
open Q484.Arch

variable {d L H J B q : ℕ} {K C : ℝ}

private theorem word_norm_le (z : Fin d → ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hz : ∀ i, ‖z i‖ ≤ r) (l : List (Fin d)) :
    ‖(l.map z).prod‖ ≤ r ^ l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
    exact mul_le_mul (hz i) ih (norm_nonneg _) hr

variable (hl : 0 < L) (ha : 1 ≤ K) (hc : 0 ≤ C) (cut : 8 * C ≤ L)
    (cost : (2 : ℝ) ^ H * (K * (2 * L)) ^ J * (4 * (L : ℝ) + 1) ^ d ≤ 2 ^ B)
    (hb : B ≤ q) (hd : J + d < q)
    (c : (Fin d → ℤ) → ℂ) (z : (Fin d → ℤ) → Fin d → ℂ)
    (hz : ∀ u i, ‖z u i‖ ≤ K * (shellRadius u : ℝ))
    (hdec : ∀ u, 0 < shellRadius u →
      ‖c u‖ ≤ (2 : ℝ) ^ H * (C / (shellRadius u : ℝ)) ^ q)

include hl ha hc cut cost hb hd hdec in
private theorem word_majorant (l : List (Fin d)) (h : l.length ≤ J) :
    Summable (fun u => ‖c u‖ * (K * (shellRadius u : ℝ)) ^ l.length) := by
  have hK := zero_le_one.trans ha
  obtain ⟨k, hk⟩ : ∃ k : Fin d → ℕ, (∑ i, k i) = l.length := by
    cases l with
    | nil => exact ⟨fun _ => 0, by simp⟩
    | cons j t => exact ⟨fun i => if i = j then t.length + 1 else 0, by simp⟩
  let w := fun (u : Fin d → ℤ) (_ : Fin d) => ((K * (shellRadius u : ℝ) : ℝ) : ℂ)
  have hw (u : Fin d → ℤ) (i : Fin d) : ‖w u i‖ = K * (shellRadius u : ℝ) := by
    rw [show w u i = ((K * (shellRadius u : ℝ) : ℝ) : ℂ) from rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (fourierPower_summable hl ha hc cut cost hb hd c w
    (fun u i => (hw u i).le) hdec k (hk.le.trans h)).congr ?_
  intro u
  simp only [norm_mul, norm_prod, norm_pow, hw, ← hk, Finset.prod_pow_eq_pow_sum]

include hl ha hc cut cost hb hd hz hdec in
theorem wordBound (l : List (Fin d)) (h : l.length ≤ J) :
    ∃ b : (Fin d → ℤ) → ℝ, Summable b ∧ ∀ u x,
      ‖c u * realPhase x u * (l.map (z u)).prod‖ ≤ b u := by
  refine ⟨_, word_majorant hl ha hc cut cost hb hd c hdec l h, ?_⟩
  intro u x
  simp only [norm_mul, norm_realPhase, mul_one]
  have hK := zero_le_one.trans ha
  exact mul_le_mul_of_nonneg_left (word_norm_le _ _ (by positivity) (hz u) l) (norm_nonneg _)

include hl ha hc cut cost hb hd hz hdec in
theorem wordBound_mul (a : (Fin d → ℤ) → Fin d → ℂ)
    (ha' : ∀ u i, ‖a u i‖ ≤ K * (shellRadius u : ℝ))
    (l : List (Fin d)) (h : l.length < J) (j : Fin d) :
    ∃ b : (Fin d → ℤ) → ℝ, Summable b ∧ ∀ u x,
      ‖c u * realPhase x u * (l.map (z u)).prod * a u j‖ ≤ b u := by
  refine ⟨_, word_majorant hl ha hc cut cost hb hd c hdec (j :: l) h, ?_⟩
  intro u x
  simp only [norm_mul, norm_realPhase, mul_one, List.length_cons, pow_succ]
  rw [mul_assoc]
  have hK := zero_le_one.trans ha
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (word_norm_le _ _ (by positivity) (hz u) l) (ha' u j)
      (norm_nonneg _) (by positivity)) (norm_nonneg _)

end Q484.FourierCut
