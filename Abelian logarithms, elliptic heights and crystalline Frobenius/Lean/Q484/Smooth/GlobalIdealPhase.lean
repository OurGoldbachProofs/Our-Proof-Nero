import Q484.Smooth.GlobalPhysical
import Q484.Smooth.GlobalSymbol
namespace Q484.Smooth
open Q484.Compression Q484.Corners
set_option synthInstance.maxSize 4096

theorem globalJetIdeal_phase {α β σ K G : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Fintype σ] [DecidableEq σ]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    {d N : ℕ} [NeZero N] (τ : K →+* ℂ) (full : Finset σ) (m L J : ℕ)
    (v : ↥(allSelections α (β × Fin d)) → σ → K)
    (E : Matrix ↥(allSelections α (β × Fin d)) σ ℂ) (hv : ∀ c j, τ (v c j) = E c j)
    (ζ : K) (M : α × β → Matrix (Fin d) (Fin d) ℂ)
    (q : α × β → G → Fin d → ZMod N)
    (l : ↥(allSelections α (β × Fin d)) → ZMod N)
    (f : α × β → JetIndex d J × G) (u : ℂ × (σ → ℂ))
    (h : τ (ζ ^ (globalResidue l (fun r => q r (f r).2)).val) = Complex.exp u.1)
    (hu : u.2 = globalDirection τ v (fun r => simplexNode (M r) (q r (f r).2) (f r).1)) :
    globalJetIdeal τ full m L J E ζ M q l f = phaseAction full m L u := by
  rw [phaseAction_scalar,hu,globalDirection_phase τ v E hv]
  unfold globalJetIdeal
  rw [h]

end Q484.Smooth
