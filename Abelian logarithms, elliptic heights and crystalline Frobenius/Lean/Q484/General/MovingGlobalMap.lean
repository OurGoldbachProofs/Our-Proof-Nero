import Q484.General.MovingGlobal
import Q484.General.MovingJetMap
import Q484.Upper.LetterBlocks

noncomputable section
namespace Q484.General
open Q484.Smooth Q484.Compression Q484.Corners Q484.Upper MvPolynomial
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {α β σ K G Ξ V : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype σ] [DecidableEq σ] [Field K] [NumberField K]
    [Group G] [Fintype G] [DecidableEq G] {d N k : ℕ} [NeZero N]

variable (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (full : Finset σ) (m J J₀ : ℕ) (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (s : Ξ → ℤ)
    (Z₀ : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (w : ↥(allSelections α (β × Fin d)) → σ → MvPolynomial V K)
    (χ : α × β → G → G →* Kˣ) (ζ : K) (Q : α × β → G → Fin d → ZMod N)

theorem movingBlocks_eval₂ {F : Type} [Field F] (l : Ξ) (mask : Finset (Fin k)) (he : letter l = Sum.inr mask)
    (τ : K →+* F) (y : V → F)
    (w₀ : ↥(allSelections α (β × Fin d)) → σ → K)
    (hw : ∀ i j, eval₂ τ y (w i j) = τ (w₀ i j)) :
    (movingBlocks P₀ full m J J₀ s w χ ζ Q l).map (eval₂Hom τ y) =
      (letterBlocks P₀ full m J J₀ letter s Z₀ w₀ χ ζ Q l).map τ := by
  rw [letterBlocks_right P₀ full m J J₀ letter s Z₀ _ χ ζ Q l mask he]
  have hh (x : Subtype P₀) := movingJet_eval₂ full m J J₀
    (fun i j => C (s l : K) * w i j) (multiJetWord pattern) (multiCharacter χ)
    (fun _ g => (ζ ^ s l) ^ (globalResidue x.val (fun r => Q r (g r))).val) τ y
    (fun i j => (s l : K) * w₀ i j) (by
      intro i j
      change eval₂ τ y (C (s l : K) * w i j) = _
      rw [eval₂_mul, eval₂_C, hw, map_mul])

  ext i j
  simp only [movingBlocks, Matrix.map_apply, globalBlocks, Matrix.submatrix_apply,
    Matrix.blockDiagonal_apply, Prod.fst_swap, Prod.snd_swap]
  split
  · exact congrFun (congrFun (hh _) i.2) j.2
  · simp

end Q484.General

