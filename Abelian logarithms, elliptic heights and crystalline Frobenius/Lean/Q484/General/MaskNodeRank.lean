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

theorem mask_node_rank
    (maskCorr : Matrix (Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀)))
      (Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))) K)
    (U : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V K))

    (y : V → K) (ρ : K →+* ℂ) (l : Ξ) :
    (((maskPolynomial P₀ full m J J₀ letter s Z₀ w χ ζ Q maskCorr U l).map (eval y)).map ρ -
      ((physicalPolynomial P₀ full m J J₀ letter s Z₀ w χ ζ Q U l).map (eval y)).map ρ).rank ≤
      (1 - maskCorr).rank := by
  let A := letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l
  cases h : (letter l).isLeft with
  | true =>
    have he : maskPolynomial P₀ full m J J₀ letter s Z₀ w χ ζ Q maskCorr U l =
        physicalPolynomial P₀ full m J J₀ letter s Z₀ w χ ζ Q U l := by
      ext i j : 1
      simp [maskPolynomial, physicalPolynomial, polyAssembly, fusedLetter, h]
    rw [he, sub_self, Matrix.rank_zero]
    exact Nat.zero_le _
  | false =>
    have he : (maskPolynomial P₀ full m J J₀ letter s Z₀ w χ ζ Q maskCorr U l).map (eval y) =
        A * maskCorr := by
      ext i j
      simp only [maskPolynomial, polyAssembly, fusedLetter, Matrix.map_apply, Matrix.of_apply, h, Bool.false_eq_true, ite_false, eval_C, A]
    have hf : (physicalPolynomial P₀ full m J J₀ letter s Z₀ w χ ζ Q U l).map (eval y) = A := by
      ext i j
      simp [physicalPolynomial, polyAssembly, fusedLetter, h, A]
    rw [he, hf]
    exact Q484.Local.wordLocalCost ρ A maskCorr (A.map ρ) (cost := 0)
      (by simp) |>.trans (by simp)
end Q484.General


