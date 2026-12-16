import Q484.Upper.BoxDimension
import Q484.Scales.Absorption

namespace Q484.TraceNext
open Q484.Compression Q484.Scales Filter
open scoped Classical

theorem envelopeBasisCard {m D : ℕ → ℕ} (h : PaperScale m D) (z : ℝ) :
    ∀ᶠ i in atTop, smoothR (m i)^z ≤ (m i : ℝ) := by
  filter_upwards [h.precision_square 0 z, h.m_top.eventually (eventually_gt_atTop 0)]
    with i hs hm
  simp only [precision, mul_zero, Real.rpow_zero, mul_one, sq] at hs
  exact le_of_mul_le_mul_left hs (Nat.cast_pos.mpr hm)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (w : BoxInputs Ξ X D κ W k m J d₀ N full q)

theorem envelopeBasis {R₀ z : ℝ} (hm : 4 ≤ m) (hf : full.card ≤ m)
    (hx : 0 < Fintype.card X)
    (hX : (Fintype.card X : ℝ) ≤ 2^((m:ℝ)*R₀^z))
    (hpoly : (m:ℝ)*R₀^z ≤ ((m^3:ℕ):ℝ))
    (hL : w.L₀ ≤ 2^(m^4)) (he : (2:ℝ)^(-(m:ℝ)^4)/3 ≤ w.ε)
    (ha : w.a₁ ≤ 2^(m^4)) (hb : w.b₁ ≤ 2^(m^4)) :
    w.bound ≤ (2:ℝ)^(m^10) := by
  have hm1 : 1 ≤ m := by omega
  have hsq : m ≤ m^2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hm1 (show 1 ≤ 2 by decide)
  have hcard : Fintype.card X ≤ 2^(m^4) := by
    have h₃ := hX.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpoly)
    rw [Real.rpow_natCast] at h₃
    have h₄ : Fintype.card X ≤ 2^(m^3) := by exact_mod_cast h₃
    exact h₄.trans (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right hm1 (by decide : 3 ≤ 4)))
  have hu := Q484.Upper.boxBoundPoly w hm hsq hf (le_refl (10:ℝ)) hL he ha hb hx hcard
  rw [show (10:ℝ) = ((10:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    ← Nat.cast_pow, Real.rpow_natCast] at hu
  exact hu

end Q484.TraceNext
