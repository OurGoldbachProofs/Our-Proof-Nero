import Q484.Tensor.ProbeOrdinaryLimit
import Q484.Spectral.SystemBounds

namespace Q484.Tensor
open Q484.Spectral Filter Topology
open scoped Classical
noncomputable section

variable {α : Type*} {S : Type} [Fintype S] [hS : Nonempty S]
    (Q : α → OrdinarySystem S) (U : Ultrafilter α)
    (D : S → Type) [∀ s, Fintype (D s)] (V : (∀ s, D s) → ℂ)

include hS in
theorem probeValueLimit_exists :
    ∃ v : ℝ, Tendsto (fun i => (Q i).value D V) (U : Filter α) (𝓝 v) := by
  obtain ⟨site⟩ := ‹Nonempty S›
  have hm : Set.Icc 0 (Fintype.card (∀ s, D s) : ℝ) ∈
      Ultrafilter.map (fun i => (Q i).value D V) U := by
    change ∀ᶠ i in (U : Filter α), (Q i).value D V ∈
      Set.Icc 0 (Fintype.card (∀ s, D s) : ℝ)
    refine Eventually.of_forall fun i => ⟨(Q i).nonneg D V, ?_⟩
    exact spectrum_card_bound site V ((Q i).value D)
      ((Q i).value (fun s => (∀ j, D j) × D s)) ((Q i).value (fun _ => Unit))
      ((Q i).mono _ _) ((Q i).add D _) ((Q i).mono _ _) ((Q i).unit 1 one_ne_zero)
  obtain ⟨v, _, hv⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  exact ⟨v, hv⟩

def probeValueLimit : ℝ := (probeValueLimit_exists Q U D V).choose

theorem probeValueLimit_tendsto :
    Tendsto (fun i => (Q i).value D V) (U : Filter α) (𝓝 (probeValueLimit Q U D V)) :=
  (probeValueLimit_exists Q U D V).choose_spec

def probeLimitSystem : OrdinarySystem S :=
  probeOrdinaryLimit U Q (probeValueLimit Q U)
    (by intro E inst T; exact probeValueLimit_tendsto Q U E T)

theorem probeLimitSystem_value :
    (probeLimitSystem Q U).value D V = probeValueLimit Q U D V := rfl

end
end Q484.Tensor
