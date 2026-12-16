import Q484.General.WeightedWords
import Q484.Upper.RegisterGrid

namespace Q484.General
open Q484.Upper Q484.Smooth Q484.Tensor Q484.Readout Q484.Compression
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

noncomputable def weightedGrid {σ Ξ X D κ W Ω ι : Type} [Fintype σ] [DecidableEq σ]
    {k m J d₀ N n₀ : ℕ} {full : Finset σ}
    {q : Fin n₀ → ℕ} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : RegisterGrid Ξ X D κ W k m J d₀ N full q)
    (f : Ω → ι → Ξ) (w : Ω → ι → ℂ) (S : Finset ι) :
    RegisterGrid Ω X D κ W k m J d₀ N full q where
  U₀ := fun l => ∑ j ∈ S, w l j • u.U₀ (f l j)
  M := fun l a => ∑ j ∈ S, w l j • u.M (f l j) a
  cost := fun l => ∑ j ∈ S, u.cost (f l j)
  bound := u.bound
  grid := by
    intro b hb
    obtain ⟨i,p,hpi,hi,hp,hr⟩ := u.grid hb
    exact ⟨i,p,hpi,hi,hp,weighted_words i p hpi u.U₀ u.M u.cost hr f w S⟩

end Q484.General
