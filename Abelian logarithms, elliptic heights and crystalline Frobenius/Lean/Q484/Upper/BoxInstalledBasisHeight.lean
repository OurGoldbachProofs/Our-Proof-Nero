import Q484.Upper.RawBasisHeight
import Q484.Corners.BoxInstall
namespace Q484.Upper
open Q484.Compression Q484.Smooth Q484.Tensor Q484.Readout Q484.Corners
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X P κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)]
    {Λ₀ W₀ : Type} [Fintype Λ₀] [DecidableEq Λ₀] [Fintype W₀] [DecidableEq W₀]
    (u : BoxInputs Ξ X P κ W k m J d₀ N full q)
    (b : (Λ₀ × W₀) ≃ ((↥full → u.Λ) × W))



variable (V : Matrix X (RetainedBox full m J × Λ₀ × W₀ × (Fin k → Fin N)) ℂ) (A : Matrix (RetainedBox full m J × Λ₀ × W₀ × (Fin k → Fin N)) X ℂ) (L D : Matrix (RetainedBox full m J × Λ₀ × W₀ × (Fin k → Fin N)) (RetainedBox full m J × Λ₀ × W₀ × (Fin k → Fin N)) ℂ)
    (hAV : A * V = 1) (hVA : V * A = 1) (hDL : D * L = 1) (hLD : L * D = 1)
    {v a l : ℝ}
    (hV : ∀ i j, ‖V i j‖ ≤ v) (hA : ∀ i j, ‖A i j‖ ≤ a)
    (hL : ∀ i j, ‖L i j‖ ≤ l) (hD : ∀ i j, ‖D i j‖ ≤ l)

theorem boxInstalledBasisHeight {R z : ℝ} (hr : 3 ≤ R)
    (hv : 0 ≤ v) (ha : 0 ≤ a) (hl : 0 ≤ l)
    (hn : (Fintype.card X:ℝ) ≤ (2:ℝ)^(m*R^z))
    (hv' : v ≤ (2:ℝ)^(m*R^z)) (ha' : a ≤ (2:ℝ)^(m*R^z))
    (hl' : l ≤ (2:ℝ)^(m*R^z)) :
    let t := installBoxBasis u b V A L D hAV hVA hDL hLD hV hA hL hD
    t.a₁ ≤ (2:ℝ)^(m*R^(z+1)) ∧ t.b₁ ≤ (2:ℝ)^(m*R^(z+1)) := by
  have hd := Matrix.rank_mul_le_left A V
  rw [hAV, Matrix.rank_one] at hd
  exact rawBasisHeight hr hv ha hl ((Nat.cast_le.mpr (hd.trans A.rank_le_card_width)).trans hn)
    hv' ha' hl'

end Q484.Upper
