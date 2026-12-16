import Mathlib

namespace Q484.Criterion

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Transfer a single approximation to every stable orbit value (paper lines 1265–70). -/
theorem orbitApprox {ι : Type*} (W : Submodule ℂ E) (T : ι → E →L[ℂ] E)
    (stable : ∀ i, ∀ x ∈ W, T i x ∈ W) {h v : E} (hv : v ∈ W)
    (Z : ι → E) (hZ : ∀ i, Z i = T i h) (i : ι) :
    T i v ∈ W ∧ ‖Z i - T i v‖ ≤ ‖T i‖ * ‖h - v‖ := by
  refine ⟨stable i v hv, ?_⟩
  rw [hZ, ← map_sub]
  exact (T i).le_opNorm _

/-- The two fixed independent values give the eventual rank lower bound.
The subspaces and approximants may both vary with the level. -/
theorem eventualOrbitRank [FiniteDimensional ℂ E] {α : Type*} {l : Filter α}
    (W : α → Submodule ℂ E) {Z : Fin 2 → E} (hind : LinearIndependent ℂ Z)
    (Y : α → Fin 2 → E) (hY : ∀ n i, Y n i ∈ W n)
    (herr : ∀ i, Tendsto (fun n => ‖Z i - Y n i‖) l (𝓝 0)) :
    ∀ᶠ n in l, 2 ≤ Module.finrank ℂ (W n) := by
  have ht : Tendsto Y l (𝓝 Z) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [norm_sub_rev (Z i)] using herr i
  filter_upwards [ht.eventually hind.eventually] with n hn
  have hi : LinearIndependent ℂ (fun i => (⟨Y n i, hY n i⟩ : W n)) :=
    LinearIndependent.of_comp (W n).subtype hn
  simpa using hi.fintype_card_le_finrank

end Q484.Criterion
