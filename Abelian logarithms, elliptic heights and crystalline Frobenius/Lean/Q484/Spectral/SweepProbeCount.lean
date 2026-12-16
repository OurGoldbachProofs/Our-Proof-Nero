import Q484.Spectral.SweepProfileCost
import Q484.Spectral.SweepFactor

namespace Q484.Spectral
open Finset Real
open scoped Classical

variable {C I : Type} [Fintype C] [Fintype I] {l u : ℝ}
    (p : ↥(sweepProfiles C I l u)) (c : C)

theorem sweepProbeNonempty : (sweepLocalWords I (p.val c)).Nonempty := by
  rcases p with ⟨p,hp⟩
  obtain ⟨w,_,rfl⟩ := mem_image.mp hp
  exact ⟨w c, mem_filter.mpr ⟨mem_univ _, fun _ => rfl⟩⟩

theorem sweepProbeCount :
    (p.val c 0).val + (p.val c 1).val + (p.val c 2).val = Fintype.card I := by
  obtain ⟨w,hw⟩ := sweepProbeNonempty p c
  have he := (mem_filter.mp hw).2
  rw [← he 0, ← he 1, ← he 2]
  have hcount (j : Fin 3) : (univ.filter fun i => w i = j).card =
      ∑ i, if w i = j then (1 : ℕ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [hcount, hcount, hcount, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : I, (1 : ℕ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      generalize w i = j
      fin_cases j <;> decide
    _ = _ := by simp

theorem sweepProbeLog :
    0 ≤ log (sweepLocalWords I (p.val c)).card / log 2 ∧
    log (sweepLocalWords I (p.val c)).card / log 2 ≤ 2 * (Fintype.card I : ℝ) := by
  have hlo : 1 ≤ ((sweepLocalWords I (p.val c)).card : ℝ) := by
    exact_mod_cast (show 1 ≤ (sweepLocalWords I (p.val c)).card from
      Finset.card_pos.mpr (sweepProbeNonempty p c))
  have hhi : ((sweepLocalWords I (p.val c)).card : ℝ) ≤ (2 : ℝ)^(2*Fintype.card I) := by
    have hh : (sweepLocalWords I (p.val c)).card ≤ 3 ^ Fintype.card I := by
      simpa using Finset.card_le_univ (sweepLocalWords I (p.val c))
    rw [pow_mul]
    exact le_trans (show ((sweepLocalWords I (p.val c)).card : ℝ) ≤
      (3 : ℝ)^Fintype.card I by exact_mod_cast hh)
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨div_nonneg (log_nonneg hlo) h2.le, (div_le_iff₀ h2).mpr ?_⟩
  have h := Real.log_le_log (lt_of_lt_of_le zero_lt_one hlo) hhi
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h
  exact h

end Q484.Spectral
