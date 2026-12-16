import Q484.PositiveSection.LetterTensorMul
import Q484.General.MaskPolynomial
import Q484.Tensor.LocalPath
noncomputable section
namespace Q484.Upper
open Q484.Smooth Q484.Local Q484.General Q484.Compression Q484.Corners
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {α β σ K G Ξ : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype σ] [DecidableEq σ] [Field K] [NumberField K]
    [Group G] [Fintype G] [DecidableEq G] {d N k : ℕ} [NeZero N]
    (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (full : Finset σ) (m J J₀ : ℕ) (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (s : Ξ → ℤ)
    (Z₀ : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (w : ↥(allSelections α (β × Fin d)) → σ → K)
    (χ : α × β → G → G →* Kˣ) (ζ : K) (Q : α × β → G → Fin d → ZMod N)
theorem maskShiftMul (U₀ : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (l : Ξ) (hl : (letter l).isLeft = true) :
    letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l *
      globalBlocks (fun _ : Subtype P₀ =>
        globalShiftJointField (RetainedBox full m J) (fun _ : α × β => U₀)) =
      globalBlocks (fun _ : Subtype P₀ =>
        globalShiftJointField (RetainedBox full m J) (fun r : α × β => Z₀ (l,r) * U₀)) := by
  cases he : letter l with
  | inr mask => simp [he] at hl
  | inl a =>
    rw [letterBlocks_left P₀ full m J J₀ letter s Z₀ w χ ζ Q l a he]
    exact (Q484.PositiveSection.letterTensorMul (Subtype P₀) (RetainedBox full m J)
      (fun r : α × β => Z₀ (l,r)) U₀).symm

end Q484.Upper
