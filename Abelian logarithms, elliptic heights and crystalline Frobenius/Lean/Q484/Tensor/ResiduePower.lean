import Mathlib

namespace Q484.Tensor
open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

theorem quotient_power_degree (w : Ideal (𝓞 K)) (e f : ℕ)
    [Module (ZMod p) (𝓞 K ⧸ w ^ e)] [FiniteDimensional (ZMod p) (𝓞 K ⧸ w ^ e)]
    (hn : Ideal.absNorm w = p ^ f) :
    finrank (ZMod p) (𝓞 K ⧸ w ^ e) = e * f := by
  have hc : Nat.card (𝓞 K ⧸ w ^ e) = p ^ (e * f) := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, map_pow, hn, ← pow_mul,
      Nat.mul_comm f e]
  have hp := (Fact.out : p.Prime).one_lt
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_eq_fintype_card,
    ZMod.card] at hc
  exact (pow_right_strictMono₀ hp).injective hc

theorem residue_absNorm (w : Ideal (𝓞 K)) [w.IsMaximal]
    [w.LiesOver (Ideal.span {(p : ℤ)})] :
    Ideal.absNorm w = p ^ (Ideal.span {(p : ℤ)}).inertiaDeg' w := by
  exact Ideal.absNorm_eq_pow_inertiaDeg' w (Fact.out : p.Prime)

end Q484.Tensor

