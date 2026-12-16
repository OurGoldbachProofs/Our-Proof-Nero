import Q484.Corners.SignedAtom
import Q484.Compression.AssembleGlobal
noncomputable section
namespace Q484.Corners
open Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {α β γ W Ξ X D : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
    [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype D] [DecidableEq D]
    {N n₀ k m J d₀ : ℕ} [NeZero N] {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]


variable (u : GlobalInputs Ξ X D ↥(allSelections α (β × γ)) ((↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N) × W) k m J d₀ N (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) q)
    (eγ : (α → γ) ≃ Fin n₀) (s : Ξ → ℤ)
    (d : Ξ → W × (Fin k → Fin N) → (α × (β × γ)) → ℤ)

def installAtoms (u : GlobalInputs Ξ X D ↥(allSelections α (β × γ)) ((↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N) × W) k m J d₀ N (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) q) (eγ : (α → γ) ≃ Fin n₀) (s : Ξ → ℤ) (d : Ξ → W × (Fin k → Fin N) → (α × (β × γ)) → ℤ) : GlobalInputs Ξ X D ↥(allSelections α (β × γ)) ((↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N) × W) k m J d₀ N (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) q :=
  letI := u.finΛ
  letI := u.decΛ
  { Λ := u.Λ
    finΛ := u.finΛ
    decΛ := u.decΛ
    H := u.H
    finH := u.finH
    e := u.e
    p₀ := u.p₀
    j₀ := u.j₀
    letter := u.letter
    v₀ := u.v₀
    B₀ := u.B₀
    rep := u.rep
    he := u.he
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
    x := fun l _ i w a => s l * productWeight (d l (w.2,i)) a
    Δ := fun _ a j i => fullDelta ℤ a ((collapsedEquiv ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) j) (eγ.symm i)
    proper := fun _ a => Sum.elim (properDelta ℂ a) (fun _ : α → β => (0 : ℂ))
    scalar := fun w a => Complex.log (ZMod.stdAddChar
      (∑ q : ↥((fullSelectionIndices α (β × γ))ᶜ), properDelta (ZMod N) a q * w.1 q)) }

theorem installed_atom (Λ : Set ((α → γ) → ZMod N)) (label : u.Λ ≃ ↥Λ)
    (hv : u.v₀ = fun _ t i => (label t).val (eγ.symm i))
    (h : (α → γ) → ℂ) (l : Ξ) (mask : Finset (Fin k))
    (p : Subtype (allowedLabels β Λ) × W × (Fin k → Fin N)) :
    let v := installAtoms u eγ s d
    let b := matchingEquiv β Λ label W
    let y := b (p.1,p.2.1)
    let A := gridLabelA (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) v.v₀
    let B := gridLabelB (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) (fun _ i => h (eγ.symm i))
    (∑ a, (v.x l mask p.2.2 y.2 a : ℂ) •
      atomPhase (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) A B (v.Δ y.2 a) (v.proper y.2 a) (v.scalar y.2 a)) y.1 =
      signedAtom Λ label eγ h (s l) (d l p.2) p.1 := by
  intro v b y A B
  have he : A = gridLabelA (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) (fun _ t i => (label t).val (eγ.symm i)) :=
    congrArg (gridLabelA (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β))) hv
  rw [he]
  rfl

end Q484.Corners
