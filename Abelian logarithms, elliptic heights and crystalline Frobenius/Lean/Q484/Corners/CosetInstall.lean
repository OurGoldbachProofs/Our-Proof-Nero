import Q484.Corners.Change
import Q484.Corners.Reorder
import Q484.Compression.AssembleCoset

noncomputable section
namespace Q484.Corners
open Q484.Compression Q484.Smooth Q484.Tensor Q484.Readout
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X P κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)]
    {Λ₀ W₀ : Type} [Fintype Λ₀] [DecidableEq Λ₀] [Fintype W₀] [DecidableEq W₀]
    (u : CosetInputs Ξ X P κ W k m J d₀ N full q)
    (b : (Λ₀ × W₀) ≃ ((↥full → u.Λ) × W))



variable (V : Matrix X (RetainedBox full m J × Λ₀ × W₀ × (Fin k → Fin N)) ℂ) (A : Matrix (RetainedBox full m J × Λ₀ × W₀ × (Fin k → Fin N)) X ℂ) (L D : Matrix (RetainedBox full m J × Λ₀ × W₀ × (Fin k → Fin N)) (RetainedBox full m J × Λ₀ × W₀ × (Fin k → Fin N)) ℂ)
    (hAV : A * V = 1) (hVA : V * A = 1) (hDL : D * L = 1) (hLD : L * D = 1)
    {v a l d : ℝ}
    (hV : ∀ i j, ‖V i j‖ ≤ v) (hA : ∀ i j, ‖A i j‖ ≤ a)
    (hL : ∀ i j, ‖L i j‖ ≤ l) (hD : ∀ i j, ‖D i j‖ ≤ d)

/-- Install the physical basis and its inverse while keeping the original alphabet. -/
def installCosetBasis (u : CosetInputs Ξ X P κ W k m J d₀ N full q)
    (b : (Λ₀ × W₀) ≃ ((↥full → u.Λ) × W))
    (V : Matrix X (RetainedBox full m J × Λ₀ × W₀ × (Fin k → Fin N)) ℂ) (A : Matrix (RetainedBox full m J × Λ₀ × W₀ × (Fin k → Fin N)) X ℂ) (L D : Matrix (RetainedBox full m J × Λ₀ × W₀ × (Fin k → Fin N)) (RetainedBox full m J × Λ₀ × W₀ × (Fin k → Fin N)) ℂ)
    (hAV : A * V = 1) (hVA : V * A = 1) (hDL : D * L = 1) (hLD : L * D = 1)
    {v a l d : ℝ}
    (hV : ∀ i j, ‖V i j‖ ≤ v) (hA : ∀ i j, ‖A i j‖ ≤ a)
    (hL : ∀ i j, ‖L i j‖ ≤ l) (hD : ∀ i j, ‖D i j‖ ≤ d) : CosetInputs Ξ X P κ W k m J d₀ N full q :=
  letI := u.finΛ
  letI := u.decΛ
  letI := u.finH
  let e := reorderEquiv (RetainedBox full m J) (Fin k → Fin N) b
  { Λ := u.Λ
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
    scalar := u.scalar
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
    C := changeC e V L
    R := changeR e D A
    hrc := change_rc e V L D A hAV hDL
    hcr := change_cr e V L D A hVA hLD
    a₁ := (Fintype.card (RetainedBox full m J × Λ₀ × W₀ × (Fin k → Fin N)) : ℝ) * (v * l)
    b₁ := (Fintype.card (RetainedBox full m J × Λ₀ × W₀ × (Fin k → Fin N)) : ℝ) * (d * a)
    hc₁ := changeC_bound e V L hV hL
    hr₁ := changeR_bound e D A hD hA }

theorem installCosetBasis_C :
    (installCosetBasis u b V A L D hAV hVA hDL hLD hV hA hL hD).C.submatrix id
      (reorderEquiv (RetainedBox full m J) (Fin k → Fin N) b) = V * L :=
  letI := u.finΛ
  letI := u.decΛ
  changeC_restore (reorderEquiv (RetainedBox full m J) (Fin k → Fin N) b) V L

theorem installCosetBasis_R :
    (installCosetBasis u b V A L D hAV hVA hDL hLD hV hA hL hD).R.submatrix
      (reorderEquiv (RetainedBox full m J) (Fin k → Fin N) b) id = D * A :=
  letI := u.finΛ
  letI := u.decΛ
  changeR_restore (reorderEquiv (RetainedBox full m J) (Fin k → Fin N) b) D A

end Q484.Corners



