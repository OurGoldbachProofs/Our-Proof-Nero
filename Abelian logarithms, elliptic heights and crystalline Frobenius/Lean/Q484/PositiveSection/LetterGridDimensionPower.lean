import Q484.Readout.GridComplete
import Q484.Smooth.JetLayers
import Q484.Scales.CoordinateSize
import Q484.Upper.TargetJetSize

namespace Q484.PositiveSection
open Filter Q484.Main Q484.Readout Q484.Scales Q484.Smooth
open scoped Classical

theorem letterGridDimensionPower {m aux : ℕ → ℕ} (scale : PaperScale m aux)
    (n l power : ℕ) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ j in atTop, let N := m j ^ power
    ∀ [NeZero N] (J : ℕ), J ≤ m j * ⌈smoothR (m j)⌉₊^(k+65) →
      (∀ f ∈ jetIndices l J, (∑ i, f i) ≤ m j * ⌈smoothR (m j)⌉₊^(k+65)) ∧
      Fintype.card (FullGrid (Fin n) N × ↥(jetIndices l J)) ≤ 2^auxU k (m j) := by
  filter_upwards [scale.m_top.eventually (Q484.Upper.targetJetSize18 k l),
    scale.m_top.eventually (grid_size hk (power*(n^2+n+1)+2*l))] with j hlim hsize
  intro N _ J hJ
  refine ⟨fun f hf => ((mem_jetIndices l J f).mp hf).le.trans hJ, ?_⟩
  have hg : Fintype.card (FullGrid (Fin n) N) = N^(n^2+n+1) := by
    rw [Fintype.card_congr (fullGridEquiv (Fin n) N)]
    simp only [Fintype.card_fun, Fintype.card_fin, Letter, Fintype.card_sum,
      Fintype.card_unit, Fintype.card_prod]
    congr 1
    ring
  have hj : J ≤ (m j)^2 := hJ.trans hlim.1
  refine le_trans ?_ hsize
  rw [Fintype.card_prod, hg, Fintype.card_coe, jetIndices_card_eq, pow_add (m j) (power*(n^2+n+1)) (2*l),
    pow_mul (m j) power, pow_mul (m j) 2]
  exact Nat.mul_le_mul_left _ ((coordinate_jet_bound l J).trans (Nat.pow_le_pow_left hj l))

end Q484.PositiveSection
