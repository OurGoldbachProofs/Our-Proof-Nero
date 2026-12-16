import Q484.Tensor.ProbeRescale
import Q484.Spectral.PlacedPositive

namespace Q484.Tensor
open Q484.Spectral Filter Real
open scoped Classical Topology

private theorem passLogCost {α : Type*} {U : Filter α} [U.NeBot]
    {v t w : α → ℝ} {v₀ t₀ w₀ : ℝ}
    (hv : Tendsto v U (𝓝 v₀)) (ht : Tendsto t U (𝓝 t₀)) (hw : Tendsto w U (𝓝 w₀))
    (hpos : 0 < v₀) (he : ∀ i, w i = t i * (log (v i) / log 2)) :
    w₀ = t₀ * (log v₀ / log 2) := by
  have hl : Tendsto (fun i => log (v i)) U (𝓝 (log v₀)) :=
    (Real.continuousAt_log hpos.ne').tendsto.comp hv
  refine tendsto_nhds_unique hw ((ht.mul (hl.div_const (log 2))).congr' ?_)
  exact Eventually.of_forall fun i => (he i).symm

theorem probeNormalPass {α : Type*} {S : Type} [Fintype S] {U : Filter α} [U.NeBot]
    {Q : α → OrdinarySystem S} {Q₀ : OrdinarySystem S} {t : α → ℝ} {t₀ : ℝ}
    {cost : α → ProbeGlobalCost} {cost₀ : ProbeGlobalCost} {x : S → ℝ × ℝ}
    (hQ : ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
      Tendsto (fun i => (Q i).value D V) U (𝓝 (Q₀.value D V)))
    (ht : Tendsto t U (𝓝 t₀))
    (hc : ∀ (Y : Type) [Fintype Y] (p : Y → ℝ × ℝ)
      (D : Y → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
      Tendsto (fun i => cost i Y p D V) U (𝓝 (cost₀ Y p D V)))
    (hn : ∀ i, ProbeNormal (cost i) x (Q i) (t i)) :
    ProbeNormal cost₀ x Q₀ t₀ := by
  refine ⟨ge_of_tendsto ht (Eventually.of_forall fun i => (hn i).nonneg), ?_, ?_⟩
  · intro D _ V hV
    have hv : 1 ≤ Q₀.value D V :=
      ordinary_one_le _ hV (Q₀.value D) (Q₀.value (fun _ => Unit)) (Q₀.mono _ _) Q₀.unit
    exact passLogCost (hQ D V) ht (hc S x D V) (zero_lt_one.trans_le hv)
      (fun i => (hn i).value D V hV)
  · intro Y _ f D _ V hV
    have hp : Tendsto (fun i => (Q i).placed f D V) U (𝓝 (Q₀.placed f D V)) := by
      unfold OrdinarySystem.placed
      exact hQ _ _
    exact passLogCost hp ht (hc Y (fun i => x (f i)) D V)
      (Q₀.placedPositive f D V hV) (fun i => (hn i).placed f D V hV)

end Q484.Tensor
