import Q484.General.MaskPolynomial
noncomputable section
namespace Q484.General
open Q484.Smooth Q484.Local Q484.Upper Q484.Compression Q484.Corners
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

open MvPolynomial
variable {V F : Type} [NormedField F] [Algebra K F]

theorem mask_independent
    (Z₁ : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (maskCorr : Matrix (Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀)))
      (Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))) K)
    (U : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V K))

    :
    maskPolynomial P₀ full m J J₀ letter s Z₀ w χ ζ Q maskCorr U =
    maskPolynomial P₀ full m J J₀ letter s Z₁ w χ ζ Q maskCorr U := by
  funext l
  cases h : letter l with
  | inl f =>
    ext i j : 1
    simp [maskPolynomial, polyAssembly, fusedLetter, h]
  | inr a =>
    have he : letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l =
        letterBlocks P₀ full m J J₀ letter s Z₁ w χ ζ Q l := by
      rw [letterBlocks_right P₀ full m J J₀ letter s Z₀ w χ ζ Q l a h,
        letterBlocks_right P₀ full m J J₀ letter s Z₁ w χ ζ Q l a h]
    ext i j : 1
    simp [maskPolynomial, polyAssembly, fusedLetter, h, he]
end Q484.General
