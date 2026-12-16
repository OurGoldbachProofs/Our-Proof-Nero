import Q484.Upper.PhasePerturbDirect
import Q484.Upper.PhasePerturbScale

namespace Q484.Upper
open Q484.Scales

variable {X Ω : Type} [Fintype X] [Fintype Ω] [DecidableEq X] [DecidableEq Ω]
    {V : Matrix X Ω ℂ} {A : Matrix Ω X ℂ}

theorem phaseCardEq (hAV : A * V = 1) (hVA : V * A = 1) :
    Fintype.card Ω = Fintype.card X := by
  have h := Matrix.rank_mul_le_left A V
  have h' := Matrix.rank_mul_le_left V A
  rw [hAV, Matrix.rank_one] at h
  rw [hVA, Matrix.rank_one] at h'
  exact le_antisymm (h.trans A.rank_le_card_width) (h'.trans V.rank_le_card_width)

theorem phasePerturbFinal {s κ m J full D : ℕ} {v a P H ε R z a₀ : ℝ} {sgn : ℤ}
    (hAV : A * V = 1) (hVA : V * A = 1)
    (hR : 12 ≤ R) (ht : 12 ≤ R^z) (hm : 4 ≤ m)
    (hj : (J:ℝ) ≤ m*R^z) (hf : (full:ℝ) ≤ R^z) (hsgn : sgn.natAbs ≤ 1)
    (hv : 0 ≤ v) (ha : 0 ≤ a) (hp : 0 ≤ P) (hh : 0 ≤ H) (he : 0 ≤ ε)
    (hn : (Fintype.card X:ℝ) ≤ 2^((m:ℝ)*R^z)) (hv' : v ≤ 2^((m:ℝ)*R^z))
    (ha' : a ≤ 2^((m:ℝ)*R^z))
    (hs : (s:ℝ) ≤ 2^(R^z)) (hc : (κ:ℝ) ≤ 2^(R^z))
    (hp' : P ≤ 2^(R^z)) (hh' : H ≤ 2^(R^z))
    (he' : ε ≤ (2:ℝ)^(-((m:ℝ)^3)))
    (hscale : (2:ℝ)^((m:ℝ)*R^(2*z+2)) * (2:ℝ)^(-((m:ℝ)^3)) ≤
      (2:ℝ)^(-2*precision a₀ m D)) :
    let K := J + full*(m-1)
    let L := max 1 (‖(sgn:ℂ)‖ * ((κ:ℝ) * (P * H)))
    let η := ‖(sgn:ℂ)‖ * ((κ:ℝ) * (P * ε))
    (Fintype.card Ω:ℝ)^2 * v * a * (1 * (K:ℝ) * (max 1 ((s:ℝ) * L))^K * η) ≤
      (2:ℝ)^(-2*precision a₀ m D) := by
  intro K L η
  rw [phaseCardEq hAV hVA]
  refine le_trans (phasePerturbDirect hR ht hm hj hf hsgn hv ha hp hh he hn hv' ha'
    hs hc hp' hh') ?_
  refine le_trans ?_ hscale
  exact mul_le_mul_of_nonneg_left he' (by positivity)

end Q484.Upper

