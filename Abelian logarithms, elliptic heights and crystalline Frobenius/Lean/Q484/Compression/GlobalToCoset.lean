import Q484.Compression.AssembleGlobal
import Q484.Compression.AssembleCoset

noncomputable section
namespace Q484.Compression.GlobalInputs
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : GlobalInputs Ξ X D κ W k m J d₀ N full q)

def toCoset : CosetInputs Ξ X D κ W k m J d₀ N full q where
  Λ := u.Λ
  finΛ := u.finΛ
  decΛ := u.decΛ
  H := u.H
  finH := u.finH
  e := u.e
  p₀ := u.p₀
  j₀ := u.j₀
  letter := u.letter
  x := u.x
  v₀ := u.v₀
  B₀ := u.B₀
  rep := u.rep
  he := u.he
  Δ := u.Δ
  proper := u.proper
  scalar := fun w a _ => u.scalar w a
  hq := u.hq
  hsize := u.hsize
  hm := u.hm
  base := u.base
  L₀ := u.L₀
  ε := u.ε
  hL := u.hL
  hε := u.hε
  hbnd := u.hbnd
  hgap := u.hgap
  C := u.C
  R := u.R
  hrc := u.hrc
  hcr := u.hcr
  a₁ := u.a₁
  b₁ := u.b₁
  hc₁ := u.hc₁
  hr₁ := u.hr₁

theorem toCoset_data : u.toCoset.data = u.data := by rfl
theorem toCoset_bound : u.toCoset.bound = u.bound := by rfl

end Q484.Compression.GlobalInputs
