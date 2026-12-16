import Q484.General.MovingMaskEval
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

theorem moving_mask_word
    (Apoly : Ξ → Matrix (Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀)))
      (Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))) (MvPolynomial V K))
    (maskCorr : Matrix (Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀)))
      (Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))) K)
    (U : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V K))
    (y : V → K)
    (he : ∀ l mask, letter l = .inr mask →
      (Apoly l).map (eval y) = letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l)
    (L : List Ξ) :
    ((L.map (movingMaskPolynomial P₀ full m J J₀ letter Apoly maskCorr U)).prod).map (eval y) =
    (L.map (fun l => (maskPolynomial P₀ full m J J₀ letter s Z₀ w χ ζ Q maskCorr U l).map (eval y))).prod := by
  rw [← moving_mask_eval P₀ full m J J₀ letter s Z₀ w χ ζ Q Apoly maskCorr U y he]
  induction L with
  | nil =>
    ext i j
    simp [Matrix.one_apply, apply_ite (eval y)]
  | cons l L ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← ih]
    exact map_mul (eval y).mapMatrix _ _
end Q484.General
