import Q484.Smooth.GlobalPhysical
import Q484.Smooth.GlobalBlocks

namespace Q484.CompareFull
open Q484.Smooth Q484.Compression Q484.Corners
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

theorem heightGlobalBlocks {K Λ X : Type} [Field K] [DecidableEq Λ]
    (τ : K →+* ℂ) (Z : Λ → Matrix X X K) :
    (globalBlocks Z).map τ = globalBlocks (fun i => (Z i).map τ) := by
  ext ⟨i,x⟩ ⟨j,y⟩ : 1
  by_cases h : i = j <;> simp [globalBlocks, Matrix.blockDiagonal_apply, h]

private theorem heightLetter {σ G C R α K : Type} [Field K] [Group G] [Fintype G]
    [DecidableEq G] [Fintype C] [Fintype σ] [DecidableEq σ]
    [Fintype R] [DecidableEq R] [Fintype α] {d : ℕ}
    (τ : K →+* ℂ) (full : Finset σ) (m L J : ℕ) (v : α → σ → K)
    (w : α → R → List (Fin d)) (χ : C → G →* Kˣ)
    (μ : RetainedBox full m L → C → K)
    (χτ : C → G →* ℂˣ) (hχ : ∀ c g, (χτ c g : ℂ) = τ (χ c g : K)) :
    (jetLetter full m L J v w χ μ).map τ =
      jetLetter full m L J (fun i j => τ (v i j)) w χτ (fun a c => τ (μ a c)) := by
  have hf (a) : (jetFourierPhase χ (μ a)).map τ =
      jetFourierPhase χτ (fun c => τ (μ a c)) := by
    ext i j : 1
    simp only [jetFourierPhase, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
      map_inv₀, map_natCast, hχ]
  have hv (i) : (retainedPhaseK full m L (v i)).map τ =
      retainedPhaseK full m L (fun j => τ (v i j)) := by
    rw [retainedPhaseK_map]
    rfl
  unfold jetLetter
  rw [jetDescent]
  simp only [hf, hv]
  <;> rfl

theorem heightGlobalJet {α β σ K G : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [Fintype σ] [DecidableEq σ] [Field K]
    [Group G] [Fintype G] [DecidableEq G] {d N : ℕ} [NeZero N]
    (τ : K →+* ℂ) (full : Finset σ) (m L J : ℕ)
    (v : ↥(allSelections α (β × Fin d)) → σ → K)
    (χ : α × β → G → G →* Kˣ) (ζ : K)
    (q : α × β → G → Fin d → ZMod N)
    (l : ↥(allSelections α (β × Fin d)) → ZMod N)
    (χτ : α × β → G → G →* ℂˣ) (hχ : ∀ r a b, (χτ r a b : ℂ) = τ (χ r a b : K)) :
    (globalJet full m L J v χ ζ q l).map τ =
      globalJet full m L J (fun i j => τ (v i j)) χτ (τ ζ) q l := by
  have hc (a b : α × β → G) :
      (multiCharacter χτ a b : ℂ) = τ (multiCharacter χ a b : K) := by
    change (Units.coeHom ℂ) (∏ r, χτ r (a r) (b r)) =
      τ ((Units.coeHom K) (∏ r, χ r (a r) (b r)))
    rw [map_prod, map_prod, map_prod]
    exact Finset.prod_congr rfl (fun r _ => hχ r (a r) (b r))
  unfold globalJet
  rw [heightLetter τ full m L J v _ (multiCharacter χ) _ (multiCharacter χτ) hc]
  simp only [map_pow]

end Q484.CompareFull
