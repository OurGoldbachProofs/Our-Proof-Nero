import Q484.JointCrystal.CurveBoxShortChord
import Q484.Crystal.TraceSlopeBallBound

namespace Q484.JointCrystal
open Q484.Crystal

theorem curveBoxShortBound {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CharZero K] [DecidableEq K] (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (ha : ‖W.a₄‖ ≤ 1) (hb : ‖W.a₆‖ ≤ 1)
    (N : ℕ) (positive : 0 < N) (unit : ‖(N : K)‖ = 1)
    (card : Nat.card {P : W.Point // N • P = 0} = N^2)
    (b : W.Point → K)
    (add : ∀ P Q : W.Point, N • P = 0 → N • Q = 0 → P ≠ 0 → Q ≠ 0 →
      affineCoords W P false ≠ affineCoords W Q false →
      b (P+Q) = b P + b Q - (affineCoords W P true - affineCoords W Q true) /
        (affineCoords W P false - affineCoords W Q false))
    (T : W.Point) (hT : N • T = 0) (nz : T ≠ 0) :
    ‖affineCoords W T false‖ ≤ 1 ∧ ‖2 * affineCoords W T true‖ ≤ 1 ∧ ‖b T‖ ≤ 1 := by
  have h := trace_slope_ball_bound W h₁ h₂ h₃ ha hb N positive card b add T hT nz
  rw [unit,one_pow,div_one] at h
  refine ⟨h.1,?_,h.2⟩
  have mul {a b : K} (u : ‖a‖ ≤ 1) (v : ‖b‖ ≤ 1) : ‖a*b‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ u (norm_nonneg _) v
  have sub {a b : K} (u : ‖a‖ ≤ 1) (v : ‖b‖ ≤ 1) : ‖a-b‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le u (by rwa [norm_neg]))
  have four : ‖(4 : K)‖ ≤ 1 := by
    simpa using IsUltrametricDist.norm_natCast_le_one K 4
  have neg : ‖(-4 : K)‖ ≤ 1 := by rwa [norm_neg]
  have hsq : ‖2 * affineCoords W T true‖^2 ≤ 1 := by
    rw [← norm_pow,curveBoxShortEqn W h₁ h₂ h₃ T nz]
    exact sub (sub (mul four (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h.1))
      (mul (mul neg ha) h.1)) (mul neg hb)
  nlinarith

end Q484.JointCrystal
