import Q484.Scales.PhysicalCut
import Q484.Scales.PhysicalLimit
import Q484.Scales.PhysicalBase
import Q484.Scales.PhysicalLength
import Q484.Scales.PhysicalRound
import Q484.Scales.PhysicalWidth
import Q484.Scales.Absorption
import Q484.Upper.NodeNumbers

namespace Q484.Scales.PaperScale
open Filter Q484.Upper

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem physical_parameters {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let t := U^100
      let N := U^2
      let L₀ := 2*N
      let J₁ := 5*U
      let J₂ := 5*U*t
      let P := precision a (m i) (D i)
      ∀ s : ℕ, s ≤ U → ∀ W W₁ : ℝ, 0 ≤ W → W ≤ W₁ → W₁ ≤ (m i:ℝ)*smoothR (m i)^C →
        let K := physicalK P W₁
        let W₀ := physicalW W
        let b₀ := physicalBase U s K W₀
        let L := physicalLength U s b₀ K
        L ≤ 2^N ∧ (N:ℝ) ≤ (U:ℝ)^2 ∧ 6*W₁ ≤ (K:ℝ) ∧ P/3 ≤ (K:ℝ) ∧
        b₀+K+1+t*((b₀+K+1)+s*((b₀+K+1)+(b₀+K+1))+(b₀+K+1)) ≤ L ∧
        (2:ℝ)^W+1 ≤ 2^W₀ ∧ t ≤ 2^L₀ ∧ s+2 ≤ 2^L₀ ∧ N ≤ L₀ ∧
        U^380+2*L₀+K+W₀*t+3+J₁+L₀+(2*K+2*L₀+5)*(s+1)+K+2*L₀+6 ≤ b₀ ∧
        J₂+2*L₀+6+(5*L₀+6)*(s+2)*t+U^380 ≤ nodeBits U (upperQ a (m i) (D i)) := by
  filter_upwards [h.physical_limit hk, h.precision_square a 0, h.precision_square 0 C,
    h.threshold (show 0 < a/2 by positivity) 12, h.m_top.eventually (eventually_ge_atTop 1024),
    h.D_top.eventually (eventually_gt_atTop 0)] with i hi hP hR h12 hm hd
  intro U t N L₀ J₁ J₂ P s hs W W₁ hw hle hW K W₀ b₀ L
  obtain ⟨hu, hsize, hexp⟩ := hi
  have hp : 0 ≤ P := by unfold P precision; positivity
  have hp' : P ≤ (m i:ℝ)^2 := by simpa [P] using hP
  have hw' : W₁ ≤ (m i:ℝ)^2 := hW.trans (by simpa [precision] using hR)
  obtain ⟨hkw, hkP, hBW, hK, hW₀⟩ := physical_round hm hp hp' hw hle hw'
  have hb := physical_base_bound hu hs hsize hK hW₀
  have hL := physical_length_bound hu hs hsize hb hK
  have hU : 0 < U := lt_of_lt_of_le (by decide : 0 < 1024) hu
  have hUN : U ≤ N := by simpa [N] using Nat.pow_le_pow_right hU (by decide : 1 ≤ 2)
  obtain ⟨ht, hs', hN⟩ := physical_width hu hs
  refine ⟨hL.trans (hexp.trans (Nat.pow_le_pow_right (by decide) hUN)), by simp [N],
    hkw, hkP, le_rfl, hBW, ht, hs', hN, le_rfl, ?_⟩
  have hQ : (m i:ℝ) ≤ (upperQ a (m i) (D i):ℝ) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith : 1 ≤ (D i:ℝ)^(a/2))).trans
      (upperQ_bounds (by omega) hd h12).1
  exact (Nat.le_div_iff_mul_le (show 0 < 4*U^102 by positivity)).mpr
    ((physical_cut hu hs hsize).trans (Nat.cast_le.mp hQ))

end Q484.Scales.PaperScale
