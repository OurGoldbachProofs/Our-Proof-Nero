import Q484.Corners.LatticePerturb
import Q484.Tensor.Rank

noncomputable section
namespace Q484.Corners
open Q484.Compression Q484.Smooth MvPolynomial
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {α β γ I X : Type} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
  [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N]
local notation "S" => (allSelections α (β × γ))
local notation "P₁" => ↥((fullSelectionIndices α (β × γ))ᶜ)
local notation "F" => (collapsedFull P₁ (α → β))
local notation "G" => (α × (β × γ))
local notation "Σ₁" => (P₁ ⊕ (α → β))

variable [Fintype X] [DecidableEq X] {K : Type} [Field K]

theorem jointPerturb (m J : ℕ) (s : ℤ) (c : I → ZMod N)
    (r : I → G → ℂ) (h h' : (α → γ) → ℂ)
    (A : Matrix X (RetainedBox F m J × I) ℂ) (D : Matrix (RetainedBox F m J × I) X ℂ)
    (a b U H ε : ℝ) (hA : ∀ i j, ‖A i j‖ ≤ a) (hD : ∀ i j, ‖D i j‖ ≤ b)
    (hU : 0 ≤ U) (hH : 1 ≤ H) (hε : 0 ≤ ε)
    (hr : ∀ i (q : ↥S), ‖∏ j ∈ q.val, r i j‖ ≤ U)
    (hh : ∀ g, ‖h g‖ ≤ H) (hh' : ∀ g, ‖h' g‖ ≤ H)
    (he : ∀ g, ‖h' g - h g‖ ≤ ε) (τ : K →+* ℂ) (Z : Matrix X X K)
    (T : Matrix X X ℂ) (r₁ r₀ : ℕ) (e : ℝ) :
    let E := fun f => expandMatrix (fullSelectionIndices α (β × γ)) (fullDirectionMatrix β f)
    let n := J + (F).card * (m-1)
    let M := fun f => Matrix.blockDiagonal (fun i : I => retainedMatrix F m J (polyMul
      (phaseCoupling n (fun j => ZMod.stdAddChar (c i) ^ s * expWeight j * (s : ℂ)^j)
        (phase S (rowForm (E f)) (r i)))))
    let L := max 1 (‖(s : ℂ)‖ * (Fintype.card ↥S * (U * H)))
    let δ := ‖(s : ℂ)‖ * (Fintype.card ↥S * (U * ε))
    (Z.map τ - A * M h' * D).rank ≤ r₁ →
    (∃ L₀ E₀ : Matrix X X ℂ, A * M h * D = T + L₀ + E₀ ∧ L₀.rank ≤ r₀ ∧
      ∀ i j, ‖E₀ i j‖ ≤ e) →
    ∃ L₁ E₁ : Matrix X X ℂ, Z.map τ = T + L₁ + E₁ ∧ L₁.rank ≤ r₁ + r₀ ∧
      ∀ i j, ‖E₁ i j‖ ≤ e + (Fintype.card (RetainedBox F m J × I) : ℝ)^2 * a * b *
        (1 * n * (max 1 ((Fintype.card Σ₁ : ℝ) * L))^n * δ) := by
  intro E n M L δ hZ hs
  obtain ⟨L₀,E₀,hm,hl,he₀⟩ := hs
  refine ⟨(Z.map τ - A * M h' * D) + L₀, E₀ + (A * M h' * D - A * M h * D),
    ?_, (Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add hZ hl), ?_⟩
  · rw [hm]
    abel
  · intro i j
    rw [Matrix.add_apply, Matrix.sub_apply]
    exact (norm_add_le _ _).trans (add_le_add (he₀ i j)
      (latticePerturb m J s c r h h' A D a b U H ε hA hD hU hH hε hr hh hh' he i j))

end Q484.Corners
