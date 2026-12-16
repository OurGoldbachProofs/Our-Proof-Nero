import Q484.General.DualMask
namespace Q484.General
open Q484.Smooth Q484.Local Q484.Upper Q484.Compression Q484.Corners
open scoped Classical
set_option maxHeartbeats 3200000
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


theorem dual_letter_mask (π : Equiv.Perm (JetIndex d J₀ × G)) (e : G ≃* G)
    (hπ : ∀ j g, π (j,g) = (j,e g)) (l : Ξ) (mask : Finset (Fin k))
    (he : letter l = .inr mask) :
    waveShear (polyRegister (Subtype P₀) (RetainedBox full m J) (α × β) π)
      (letterBlocks P₀ full m J J₀ letter s Z₀ w (fun a i => (χ a i).comp e.symm.toMonoidHom) ζ Q l) =
        letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l := by
  rw [letterBlocks_right P₀ full m J J₀ letter s Z₀ w _ ζ Q l mask he,
      letterBlocks_right P₀ full m J J₀ letter s Z₀ w χ ζ Q l mask he]
  have hc : (fun a i => ((χ a i).comp e.symm.toMonoidHom).comp e.toMonoidHom) = χ := by
    funext a i
    ext g
    simp
  rw [polyRegister_dualMask full m J J₀ (fun i j => (s l : K)*w i j)
    (fun a i => (χ a i).comp e.symm.toMonoidHom) (ζ ^ s l) Q
    (fun x : Subtype P₀ => x.val) π e hπ, hc]
end Q484.General
