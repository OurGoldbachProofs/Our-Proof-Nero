import Q484.Spectral.SweepProbeCount
import Q484.Spectral.SweepProfileCost

namespace Q484.Spectral
open Real Finset
open scoped Classical

variable {C I : Type} [Fintype C] [Fintype I] [Nonempty C] [Nonempty I] {l u : ℝ}

theorem sweepProbeDirect (p : ↥(sweepProfiles C I l u)) (D H aug : C → ℝ)
    (R r : ℕ) (M A L W : ℝ)
    (hC : Fintype.card C = R^r) (hI : Fintype.card I = R^3)
    (hR : 0 < R) (ha : M ≤ A) (hL : 0 ≤ L)
    (hd : ∀ c, 0 ≤ D c) (hδ : ∀ c, D c = W - H c)
    (selector : ∀ c, aug c ≤ ((p.val c 0).val : ℝ) * (M + D c) +
      ((p.val c 1).val + (p.val c 2).val : ℝ) * (A + D c) +
      (L + D c) * (log ((sweepLocalWords I (p.val c)).card : ℝ) / log 2) +
      3 * (Fintype.card I : ℝ) * H c) :
    let v := (∑ c, sweepFraction p.val c) / Fintype.card C
    v ∈ Set.Icc (0:ℝ) 1 ∧ v ≤ l+u ∧
    ∑ c, aug c / R ≤ (R : ℝ)^(r+2) * (M + (l+u)*(A-M) + L*patternEntropy v + 3*W) := by
  intro v
  have hs := sweepProfileCost p (fun c => aug c - (Fintype.card I : ℝ) * (M + 3*W))
    R r 0 (A-M) L hC hI hR le_rfl (sub_nonneg.mpr ha) hL
  have hlocal (c : C) :
      aug c - (Fintype.card I : ℝ) * (M + 3*W) ≤ ((p.val c 0).val : ℝ) * 0 +
      ((p.val c 1).val + (p.val c 2).val : ℝ) * (A-M) +
      L * (log ((sweepLocalWords I (p.val c)).card : ℝ) / log 2) := by
    have hc : ((p.val c 0).val : ℝ) + (p.val c 1).val + (p.val c 2).val =
        Fintype.card I := by exact_mod_cast sweepProbeCount p c
    have he := mul_le_mul_of_nonneg_left (sweepProbeLog p c).2 (hd c)
    linear_combination selector c + he + (M + D c) * hc +
      3 * (Fintype.card I : ℝ) * hδ c
  obtain ⟨hv, hu, hb⟩ := hs hlocal
  refine ⟨hv, hu, ?_⟩
  have hc : (∑ _c : C, ((Fintype.card I : ℝ) * (M + 3*W)) / R) =
      (R : ℝ)^(r+2) * (M + 3*W) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hC, hI,
      Nat.cast_pow, Nat.cast_pow, pow_add (R : ℝ) r 2]
    have hr : (R : ℝ) ≠ 0 := by positivity
    field_simp
  simp only [sub_div, Finset.sum_sub_distrib, hc, zero_add] at hb
  change (∑ c, aug c / R) - (R : ℝ)^(r+2) * (M + 3*W) ≤
    (R : ℝ)^(r+2) * ((l+u)*(A-M) + L*patternEntropy v) at hb
  linear_combination hb

end Q484.Spectral
