import Q484.General.FieldLetterDifference
import Q484.Upper.PolyAssembly
import Q484.Upper.PolyMask

noncomputable section
namespace Q484.Upper
open Q484.Smooth Q484.Local Q484.General Q484.Compression Q484.Corners
open scoped Classical
set_option maxHeartbeats 1600000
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

theorem physicalLetter_fused {F : Type} [Field F] (ρ : K →+* F)
    (U : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) F) :
    localPhysicalLetter P₀ full m J J₀ letter s Z₀ w χ ζ Q ρ U =
    fusedLetter (fun l => (letter l).isLeft)
      (fun i => (i.1,i.2.1.1)) (fun i r => (i.2.2 r,i.2.1.2 r)) U
      (fun l => (letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l).map ρ) := by
  funext l
  unfold localPhysicalLetter
  ext i j
  cases hl : letter l with
  | inr a => simp [fusedLetter, hl]
  | inl a =>
    by_cases h : i.1 = j.1 <;>
      simp [fusedLetter, hl, globalBlocks, Matrix.blockDiagonal_apply,
        globalShiftJointField_apply, Prod.mk.injEq, h]

theorem physicalMask_invariant (π : Equiv.Perm (JetIndex d J₀ × G))
    (u : G) (hπ : ∀ j g, π (j,g) = (j,u*g))
    (l : Ξ) (hl : (letter l).isLeft = false) :
    waveShear (polyRegister (Subtype P₀) (RetainedBox full m J) (α × β) π)
      (letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l) =
      letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l := by
  cases he : letter l with
  | inl a => simp [he] at hl
  | inr a =>
    rw [letterBlocks_right P₀ full m J J₀ letter s Z₀ w χ ζ Q l a he]
    exact polyRegister_mask full m J J₀ (fun i j => (s l : K) * w i j) χ (ζ ^ s l)
      Q (fun x : Subtype P₀ => x.val) π u hπ

end Q484.Upper
