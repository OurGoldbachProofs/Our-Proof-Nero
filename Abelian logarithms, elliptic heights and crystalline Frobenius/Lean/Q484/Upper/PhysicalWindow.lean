import Q484.Scales.PhysicalParameters
import Q484.Scales.PhysicalHeight
import Q484.Tensor.AdaptiveHeight
import Q484.Upper.PhysicalCard

namespace Q484.Upper
open Filter Q484.Scales Q484.Tensor Q484.Spectral
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def PhysicalWindow (U m D : ℕ) (a W W₁ : ℝ) : Prop :=
  NodeNumbers U (U^100) m D a W ∧
  ((U+3+U^2+2*(U^2+⌈W⌉₊)*U : ℕ) : ℝ) ≤ W₁ ∧ W ≤ W₁ ∧
  ∀ s : ℕ, s ≤ U →
    let t := U^100
    let N := U^2
    let L₀ := 2*N
    let J₁ := 5*U
    let J₂ := 5*U*t
    let P := precision a m D
    let K := physicalK P W₁
    let W₀ := physicalW W
    let b₀ := physicalBase U s K W₀
    let L := physicalLength U s b₀ K
    L ≤ 2^N ∧ (N:ℝ) ≤ (U:ℝ)^2 ∧ 6*W₁ ≤ (K:ℝ) ∧ P/3 ≤ (K:ℝ) ∧
    b₀+K+1+t*((b₀+K+1)+s*((b₀+K+1)+(b₀+K+1))+(b₀+K+1)) ≤ L ∧
    (2:ℝ)^W+1 ≤ 2^W₀ ∧ t ≤ 2^L₀ ∧ s+2 ≤ 2^L₀ ∧ N ≤ L₀ ∧
    U^380+2*L₀+K+W₀*t+3+J₁+L₀+(2*K+2*L₀+5)*(s+1)+K+2*L₀+6 ≤ b₀ ∧
    J₂+2*L₀+6+(5*L₀+6)*(s+2)*t+U^380 ≤ nodeBits U (upperQ a m D)

theorem physicalWindow {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ i in atTop, PhysicalWindow (auxU k (m i)) (m i) (D i) a
      ((m i:ℝ)*smoothR (m i)^C) ((m i:ℝ)*smoothR (m i)^(C+1)) := by
  filter_upwards [node_numbers h hk ha C, h.physical_parameters hk ha (C+1),
    h.physical_height hk hC] with i nums params height
  have hW : 0 ≤ (m i:ℝ)*smoothR (m i)^C :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (smoothR_pos _).le _)
  obtain ⟨hsize,hWW⟩ := height _ hW le_rfl
  exact ⟨nums,hsize,hWW,fun s hs => params s hs _ _ hW hWW le_rfl⟩

end Q484.Upper
