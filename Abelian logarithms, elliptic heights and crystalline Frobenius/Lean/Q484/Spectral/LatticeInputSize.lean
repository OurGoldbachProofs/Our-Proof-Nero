import Q484.Spectral.SweepBoundary
import Q484.Spectral.SweepChamber

namespace Q484.Spectral
open Finset
open scoped Classical
noncomputable section
attribute [local instance] FixedPorts.positive LatticePorts.positive

def latticeBoxEquiv (R r : ℕ) :
    Fin (R * R^(r+2)) ≃ (Fin r → Fin R) × Fin (R^3) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, parallelBox_card, pow_succ R (r+2), mul_comm])

variable {r R : ℕ} {A : Type} [Fintype A] {P : A → FixedPorts r R}
    {g : Fin r → ℝ} (c : PortChoice P g)

theorem latticeInputSize (bits : A → ℝ) (hb : ∀ a, 0 ≤ bits a)
    (hm : ∀ a, ((P a).m : ℝ) ≤ 2 ^ bits a) :
    (Fintype.card (latticeInputs (chamberPorts P c)) : ℝ) ≤
      2 ^ sweepCapacity R (fun a => (P a).sites) bits c.star ∧
    sweepCapacity R (fun a => (P a).sites) bits c.star ≤
      (∑ a, ((P a).sites.card : ℝ) * r * bits a) * ((R^(r+2) : ℕ) : ℝ) := by
  refine ⟨?_, by rw [Nat.cast_pow]; exact sweepCapacity_bound R _ bits hb _⟩
  unfold latticeInputs sweepCapacity
  rw [Fintype.card_pi, Nat.cast_prod, Real.rpow_sum_of_pos (by norm_num : (0:ℝ) < 2)]
  refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun a _ => ?_
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi, Nat.cast_pow, Nat.cast_prod,
    ← Finset.sum_attach, Real.rpow_sum_of_pos (by norm_num : (0:ℝ) < 2),
    ← Finset.prod_pow]
  simp only [Finset.attach_eq_univ]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_coe, card_product, card_univ,
    Fintype.card_fin, Nat.cast_pow, ← pow_mul]
  rw [mul_comm _ (bits a), Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hm a) _

theorem latticeInputSize_default :
    (Fintype.card (latticeInputs (chamberPorts P c)) : ℝ) ≤
      2 ^ sweepCapacity R (fun a => (P a).sites) (fun a => (P a).m) c.star ∧
    sweepCapacity R (fun a => (P a).sites) (fun a => (P a).m) c.star ≤
      (∑ a, ((P a).sites.card : ℝ) * r * (P a).m) * ((R^(r+2) : ℕ) : ℝ) := by
  apply latticeInputSize c _ (fun _ => Nat.cast_nonneg _)
  intro a
  rw [Real.rpow_natCast]
  exact_mod_cast (Nat.lt_two_pow_self (n := (P a).m)).le

end
end Q484.Spectral
