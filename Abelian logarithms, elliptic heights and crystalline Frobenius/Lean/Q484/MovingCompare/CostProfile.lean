import Q484.MovingCompare.Cost
import Q484.Scales.UpperSufficient
import Q484.Scales.UpperTolerance

namespace Q484.MovingCompare
open Q484.Scales Filter Real

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

structure CostProfile (U W : ℝ) (q : ℕ) (P threshold : ℝ) : Prop where
  hu : 8 ≤ U
  hq : 0 < q
  hP : 0 ≤ P
  hA : 0 < 4 * U^102
  hbig : ∀ b : ℕ, (b : ℝ) ≤ W → (b : ℝ) * (4 * U^102) ≤ q
  htol : (2 : ℝ)^(-(U^350)) < 1
  hsmall : (3 / log 2) * (2 : ℝ)^(-(U^350)) + (4 * U^102)⁻¹ < 1
  hfinal : ∀ z : ℝ, z ≤ U^102 →
    ((3 / log 2) * (2 : ℝ)^(-(U^350)) + (4 * U^102)⁻¹)*z ≤ 1
  control : ∀ t : ℕ, (t : ℝ) ≤ U^100 →
      (∀ (s bits : ℕ) (fieldCost discCost normG J : ℝ),
        (s : ℝ) ≤ U → (bits : ℝ) ≤ W → J ≤ W * log 2 →
        normG = 2 * ((bits : ℝ) * log 2) + (s : ℝ) * (2 * ((bits : ℝ) * log 2) + J) →
        fieldCost ≤ W → discCost ≤ W →
        fieldCost + discCost + q + t * (normG / log 2) + q ≤
          threshold * 2 * (P / 3)) ∧
      (∀ N V B ε roundErr : ℝ, 0 ≤ N → 0 ≤ V → 0 ≤ B → 0 ≤ ε →
        N ≤ (2 : ℝ)^W → V ≤ (2 : ℝ)^(U+1) → B ≤ (2 : ℝ)^W →
        ε ≤ (2 : ℝ)^(U - U^400) → roundErr ≤ (2 : ℝ)^(-(U^380)) →
        (t : ℝ) * V^(t-1) * ε + N * ((2 : ℝ)^(-(q : ℝ)) * B^t +
          (2 : ℝ)^(P/3) * ((t : ℝ) * B^(t-1) * (2 : ℝ)^(-P))) + roundErr ≤ (2 : ℝ)^(-(U^350)))

theorem moving_cost_profile {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ i in atTop,
      let U := (auxU k (m i) : ℝ)
      let W := (m i : ℝ) * smoothR (m i)^C
      let q := upperQ a (m i) (D i)
      let P := precision a (m i) (D i)
      CostProfile U W q P ((D i : ℝ)^(-a)) := by
  filter_upwards [moving_cost h hk ha C] with i hi
  obtain ⟨hu,hq,hP,hA,hbig,htol,hsmall,hfinal,control⟩ := hi
  exact ⟨hu,hq,hP,hA,hbig,htol,hsmall,hfinal,control⟩

end Q484.MovingCompare
