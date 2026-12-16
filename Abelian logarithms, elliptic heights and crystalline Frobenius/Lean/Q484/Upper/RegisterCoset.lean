import Q484.Upper.RegisterGrid
import Q484.Compression.AssembleCoset

namespace Q484.Upper
open Q484.Smooth Q484.Tensor Q484.Readout Q484.Compression
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}

noncomputable def registerCoset {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ}
    {q : Fin n₀ → ℕ} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : CosetInputs Ξ X D κ W k m J d₀ N full q) :
    RegisterGrid Ξ X D κ W k m J d₀ N full q :=
  ⟨u.U₀, u.M, u.cost, u.bound, fun {_} h => u.grid h⟩

end Q484.Upper
