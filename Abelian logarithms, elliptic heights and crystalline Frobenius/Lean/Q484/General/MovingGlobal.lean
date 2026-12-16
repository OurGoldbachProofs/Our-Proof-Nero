import Q484.General.MovingJet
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

def movingGlobalJet (full : Finset σ) (m L J : ℕ)
    (v : ↥(allSelections α (β × Fin d)) → σ → MvPolynomial V K)
    (χ : α × β → G → G →* Kˣ) (ζ : K)
    (q : α × β → G → Fin d → ZMod N)
    (l : ↥(allSelections α (β × Fin d)) → ZMod N) :=
  movingJet full m L J v (multiJetWord pattern) (multiCharacter χ)
    (fun _ g => ζ ^ (globalResidue l (fun r => q r (g r))).val)

variable (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (full : Finset σ) (m J J₀ : ℕ) (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (s : Ξ → ℤ)
    (Z₀ : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (w : ↥(allSelections α (β × Fin d)) → σ → MvPolynomial V K)
    (χ : α × β → G → G →* Kˣ) (ζ : K) (Q : α × β → G → Fin d → ZMod N)

def movingBlocks (l : Ξ) :=
  (Matrix.blockDiagonal (fun x : Subtype P₀ =>
    movingGlobalJet full m J J₀ (fun i j => (C (s l : K) : MvPolynomial V K) * w i j)
      χ (ζ ^ s l) Q x.val)).submatrix Prod.swap Prod.swap

theorem movingBlocks_eval (l : Ξ) (mask : Finset (Fin k)) (he : letter l = Sum.inr mask)
    (y : V → K) :
    (movingBlocks P₀ full m J J₀ s w χ ζ Q l).map (eval y) =
      letterBlocks P₀ full m J J₀ letter s Z₀ (fun i j => eval y (w i j)) χ ζ Q l := by
  rw [letterBlocks_right P₀ full m J J₀ letter s Z₀ _ χ ζ Q l mask he]
  have hh (x : Subtype P₀) := movingJet_eval full m J J₀
    (fun i j => C (s l : K) * w i j) (multiJetWord pattern) (multiCharacter χ)
    (fun _ g => (ζ ^ s l) ^ (globalResidue x.val (fun r => Q r (g r))).val) y
  simp only [map_mul, eval_C] at hh
  ext i j
  simp only [movingBlocks, Matrix.map_apply, globalBlocks, Matrix.submatrix_apply,
    Matrix.blockDiagonal_apply, Prod.fst_swap, Prod.snd_swap]
  split
  · exact congrFun (congrFun (hh _) i.2) j.2
  · exact map_zero _

end Q484.General
