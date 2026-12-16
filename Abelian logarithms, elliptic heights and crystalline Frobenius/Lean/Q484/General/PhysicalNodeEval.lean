import Q484.Upper.PolyPhysicalWord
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
variable {V : Type}
    (U : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V K))
    (y : V → K)

theorem physical_node_eval_map {F : Type} [Field F] (ρ : K →+* F) (l : Ξ) :
    ((physicalPolynomial P₀ full m J J₀ letter s Z₀ w χ ζ Q U l).map (eval y)).map ρ =
    localPhysicalLetter P₀ full m J J₀ letter s Z₀ w χ ζ Q ρ
      (fun i => ((U i).map (eval y)).map ρ) l := by
  rw [physicalLetter_fused]
  ext i j : 1
  simp only [physicalPolynomial, polyAssembly, fusedLetter, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp [map_prod]

theorem physical_node_eval (l : Ξ) :
    (physicalPolynomial P₀ full m J J₀ letter s Z₀ w χ ζ Q U l).map (eval y) =
    localPhysicalLetter P₀ full m J J₀ letter s Z₀ w χ ζ Q (RingHom.id K)
      (fun i => (U i).map (eval y)) l := by
  rw [physicalLetter_fused]
  ext i j : 1
  simp only [physicalPolynomial, polyAssembly, fusedLetter, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp [map_prod]

end Q484.General
