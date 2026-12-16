import Q484.Corners.LatticeSign
import Q484.Compression.AssembleBox
noncomputable section
namespace Q484.Corners
open Matrix Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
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


variable (u : BoxInputs Ξ X D ↥(allSelections α (β × γ)) ((↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N) × W) k m J d₀ N (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) q)
    (A₀ : Matrix (α → γ) (Fin n₀) ℤ) (res : D → (α → γ) → ZMod N) (s : Ξ → ℤ)
    (d : Ξ → W × (Fin k → Fin N) → (α × (β × γ)) → ℤ)

def installBoxLattice (u : BoxInputs Ξ X D ↥(allSelections α (β × γ)) ((↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N) × W) k m J d₀ N (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) q) (A₀ : Matrix (α → γ) (Fin n₀) ℤ) (res : D → (α → γ) → ZMod N) (s : Ξ → ℤ) (d : Ξ → W × (Fin k → Fin N) → (α × (β × γ)) → ℤ) : BoxInputs Ξ X D ↥(allSelections α (β × γ)) ((↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N) × W) k m J d₀ N (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) q :=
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
    Δ := fun _ a j => A₀ᵀ *ᵥ fullDelta ℤ a ((collapsedEquiv ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) j)
    proper := fun _ a => Sum.elim (properDelta ℂ a) (fun _ : α → β => (0 : ℂ))
    scalar := fun w a y => Complex.log (ZMod.stdAddChar
      ((∑ q : ↥((fullSelectionIndices α (β × γ))ᶜ), properDelta (ZMod N) a q * w.1 q) + ∑ j, ∑ g, fullDelta (ZMod N) a (collapsedEquiv ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β) j) g * res (y j) g)) }

private theorem freezeBoxScalar {ι T D' Y : Type} [Fintype ι]
    [AddCommMonoid Y] [Module ℂ Y] (c : ι → ℂ) (f : ι → D' → T → Y)
    (g : T → D') (t : T) :
    (∑ i, c i • (fun x => f i (g x) x)) t =
      (∑ i, c i • f i (g t)) t := by
  simp only [Finset.sum_apply, Pi.smul_apply]

theorem installed_box_lattice (Λ : Set ((α → γ) → ZMod N)) (label : u.Λ ≃ ↥Λ)
    (D₀ : Matrix (Fin n₀) (α → γ) ℤ) (hv : u.v₀ = fun _ t => ColumnMap N D₀ (label t).val)
    (h : Fin n₀ → ℂ) (l : Ξ) (mask : Finset (Fin k))
    (p : Subtype (allowedLabels β Λ) × W × (Fin k → Fin N)) :
    let v := installBoxLattice u A₀ res s d
    let b := matchingEquiv β Λ label W
    let y := b (p.1,p.2.1)
    let A := gridLabelA (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) v.v₀
    let B := gridLabelB (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) (fun _ => h)
    (∑ a, (v.x l mask p.2.2 y.2 a : ℂ) •
      (fun t => atomPhase (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) A B (v.Δ y.2 a) (v.proper y.2 a) (v.scalar y.2 a (fun j => (u.e (t j)).1)) t)) y.1 =
      latticeSymbol Λ label A₀ D₀ (fun t => (u.e t).1) res h (s l) (d l p.2) p.1 := by
  intro v b y A B
  have he : A = gridLabelA (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) (fun _ t => ColumnMap N D₀ (label t).val) :=
    congrArg (gridLabelA (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β))) hv
  rw [he]
  exact freezeBoxScalar (fun a => (v.x l mask p.2.2 y.2 a : ℂ))
    (fun a c => atomPhase (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β))
      (gridLabelA (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β))
        (fun _ t => ColumnMap N D₀ (label t).val))
      B (v.Δ y.2 a) (v.proper y.2 a) (v.scalar y.2 a c))
    (fun t j => (u.e (t j)).1) y.1

end Q484.Corners
