import Q484.Smooth.GlobalShiftJointField
import Q484.Smooth.GlobalPhysicalRelabel

noncomputable section
namespace Q484.Upper
open Q484.Smooth Q484.Compression Q484.Corners
open scoped Classical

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

def letterBlocks (l : Ξ) :=
  Sum.elim (fun _ => globalBlocks (fun _ : Subtype P₀ =>
    globalShiftJointField (RetainedBox full m J) (fun a => Z₀ (l,a))))
    (fun _ => globalBlocks (fun x : Subtype P₀ =>
      globalJet full m J J₀ (fun i j => (s l : K) * w i j) χ (ζ ^ s l) Q x.val)) (letter l)

theorem letterBlocks_left (l : Ξ) (f : Fin k → ℤ) (he : letter l = Sum.inl f) :
    letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l =
      globalBlocks (fun _ : Subtype P₀ =>
        globalShiftJointField (RetainedBox full m J) (fun a => Z₀ (l,a))) := by
  unfold letterBlocks
  rw [he]
  rfl

theorem letterBlocks_right (l : Ξ) (mask : Finset (Fin k)) (he : letter l = Sum.inr mask) :
    letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l =
      globalBlocks (fun x : Subtype P₀ =>
        globalJet full m J J₀ (fun i j => (s l : K) * w i j) χ (ζ ^ s l) Q x.val) := by
  unfold letterBlocks
  rw [he]
  rfl

end Q484.Upper
