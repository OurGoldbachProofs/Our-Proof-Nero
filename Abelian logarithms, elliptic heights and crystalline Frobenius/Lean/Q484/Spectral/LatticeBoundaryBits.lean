import Q484.Spectral.LatticeLocations
import Q484.Spectral.SweepFreeCapacity

namespace Q484.Spectral
open Finset Real
open scoped Classical
attribute [local instance] FixedPorts.positive

variable {r R : ℕ} {J : Type} [Fintype J] (P : J → FixedPorts r R)

theorem latticeBoundarySize :
    (Fintype.card (latticeBoundary P) : ℝ) ≤
      2 ^ sweepFreeCapacity R (fun a => (P a).sites) (fun a => (P a).m) := by
  unfold latticeBoundary sweepFreeCapacity
  rw [Fintype.card_pi, Nat.cast_prod, Real.rpow_sum_of_pos (by norm_num : (0:ℝ) < 2)]
  refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun a _ => ?_
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi, Nat.cast_pow, Nat.cast_prod,
    ← Finset.sum_attach, Real.rpow_sum_of_pos (by norm_num : (0:ℝ) < 2),
    ← Finset.prod_pow]
  simp only [Finset.attach_eq_univ]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_coe, card_product, card_univ,
    Fintype.card_fin, Nat.cast_pow, ← pow_mul]
  rw [mul_comm _ ((P a).m : ℝ), Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_natCast]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast
    (Nat.lt_two_pow_self (n := (P a).m)).le) _

theorem latticeBoundaryBits :
    (∑ y : ↥(latticeLocations P), log (Fintype.card (latticeBoundaryAlphabet P y)) / log 2) ≤
      (∑ a, ((P a).sites.card : ℝ) * r * (P a).m) * (R:ℝ)^(r+2) := by
  have hp (y : ↥(latticeLocations P)) (_ : y ∈ univ) :
      (Fintype.card (latticeBoundaryAlphabet P y) : ℝ) ≠ 0 := by
    letI : Nonempty (latticeBoundaryAlphabet P y) := ⟨fun _ _ _ _ => 0⟩
    exact_mod_cast Fintype.card_ne_zero
  have hcard := Fintype.card_congr (latticeBoundaryEquivLocations P)
  rw [Fintype.card_pi] at hcard
  rw [← sum_div, ← Real.log_prod hp, ← Nat.cast_prod, hcard]
  refine le_trans ?_ (sweepFreeCapacity_bound R (fun a => (P a).sites)
    (fun a => (P a).m) (fun _ => Nat.cast_nonneg _))
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)),
    ← Real.log_rpow (by norm_num : (0:ℝ) < 2)]
  letI : Nonempty (latticeBoundary P) := ⟨fun _ _ _ _ => 0⟩
  exact Real.log_le_log (by positivity) (latticeBoundarySize P)

end Q484.Spectral
