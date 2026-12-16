import Q484.Readout.GridComplete
import Q484.Smooth.JetLayers
import Q484.Scales.CoordinateSize
import Q484.Tensor.CapacityLimits

namespace Q484.PositiveSection
open Filter Q484.Main Q484.Readout Q484.Scales Q484.Smooth
open scoped Classical

theorem letterGridDimension {m aux : ℕ → ℕ} (scale : PaperScale m aux)
    (n l power : ℕ) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ j in atTop, let N := m j ^ power
    ∀ [NeZero N] (J : ℕ), J ≤ jetOrder (m j) →
      (∀ f ∈ jetIndices l J, (∑ i, f i) ≤ jetOrder (m j)) ∧
      Fintype.card (FullGrid (Fin n) N × ↥(jetIndices l J)) ≤ 2^auxU k (m j) := by
  filter_upwards [Q484.Tensor.capacity_limits scale (show (0 : ℝ) < 1 by norm_num),
    scale.m_top.eventually (grid_size hk (power*(n^2+n+1)+2*l))] with j hlim hsize
  intro N _ J hJ
  refine ⟨fun f hf => ((mem_jetIndices l J f).mp hf).le.trans hJ, ?_⟩
  have hg : Fintype.card (FullGrid (Fin n) N) = N^(n^2+n+1) := by
    rw [Fintype.card_congr (fullGridEquiv (Fin n) N)]
    simp only [Fintype.card_fun, Fintype.card_fin, Letter, Fintype.card_sum,
      Fintype.card_unit, Fintype.card_prod]
    congr 1
    ring
  have hj : J ≤ (m j)^2 := hJ.trans ((Nat.le_succ _).trans hlim.2.2.2.1)
  refine le_trans ?_ hsize
  rw [Fintype.card_prod, hg, Fintype.card_coe, jetIndices_card_eq, pow_add (m j) (power*(n^2+n+1)) (2*l),
    pow_mul (m j) power, pow_mul (m j) 2]
  exact Nat.mul_le_mul_left _ ((coordinate_jet_bound l J).trans (Nat.pow_le_pow_left hj l))

end Q484.PositiveSection
