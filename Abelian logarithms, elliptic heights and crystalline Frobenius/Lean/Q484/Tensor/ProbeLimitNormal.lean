import Q484.Tensor.ProbeCompactValue
import Q484.Tensor.ProbeNormalPass
import Q484.Tensor.ProbeNormalSelector

namespace Q484.Tensor
open Q484.Spectral Filter Topology
open scoped Classical

theorem probeLimitNormal {α : Type*} (U : Ultrafilter α)
    (F : α → ProbeGlobalCost) (C : ProbeGlobalCost)
    (hc : ∀ (Y : Type) [Fintype Y] (p : Y → ℝ × ℝ)
      (D : Y → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
      Tendsto (fun i => F i Y p D V) (U : Filter α) (𝓝 (C Y p D V)))
    {S : Type} [Fintype S] [Nontrivial S] (x : S → ℝ × ℝ)
    (hn : ∀ i, ∃ Q t, ProbeNormal (F i) x Q t) :
    ∃ Q t, ProbeNormal C x Q t := by
  choose Q t h using hn
  let D := fun i => i ∈ (Set.univ : Set S) → ZMod 2
  let V := fullDiagonal (Set.univ : Set S) (ZMod 2)
  have ht : Tendsto t (U : Filter α) (𝓝 (C S x D V)) := by
    refine (hc S x D V).congr' (Eventually.of_forall fun i => ?_)
    exact ((h i).selector (vJ := F i S x D V) rfl).symm
  refine ⟨probeLimitSystem Q U, C S x D V, probeNormalPass (Q := Q) ?_ ht hc h⟩
  intro E _ T
  exact probeValueLimit_tendsto Q U E T

end Q484.Tensor
