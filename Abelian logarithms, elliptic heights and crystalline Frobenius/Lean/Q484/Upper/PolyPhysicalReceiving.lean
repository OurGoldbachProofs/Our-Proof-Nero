import Q484.Upper.PolyPhysicalWord
import Q484.Tensor.LocalPath
noncomputable section
namespace Q484.Upper
open Q484.Smooth Q484.Local Q484.General Q484.Compression Q484.Corners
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
open Q484.Tensor
variable {V F : Type} [NormedField F]

theorem physicalLetter_map (ρ : K →+* F) :
    localPhysicalLetter P₀ full m J J₀ letter s Z₀ w χ ζ Q ρ (fun a => (Z₀ a).map ρ) =
    fun l => (letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l).map ρ := by
  funext l
  unfold localPhysicalLetter
  cases hl : letter l with
  | inr a => rfl
  | inl a =>
    rw [letterBlocks_left P₀ full m J J₀ letter s Z₀ w χ ζ Q l a hl]
    ext i j
    by_cases he : i.1 = j.1 <;> by_cases hf : i.2.1.1 = j.2.1.1 <;>
      simp [globalBlocks, Matrix.blockDiagonal_apply, globalShiftJointField_apply, he, hf]

theorem physicalWordReceiving
    (U : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V K))
    (ρ : K →+* F) (x : V → F) (L : List Ξ) {M δ : ℝ} (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (hU : ∀ l ∈ L, (letter l).isLeft = true → ∀ r i j,
      localPair M δ (ρ (Z₀ (l,r) i j)) (eval x (MvPolynomial.map ρ (U (l,r) i j))))
    (hm : ∀ l ∈ L, (letter l).isLeft = false → ∀ i j,
      ‖ρ (letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l i j)‖ ≤ M) :
    let X := Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))
    let raw := letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q
    let poly := (L.map (physicalPolynomial P₀ full m J J₀ letter s Z₀ w χ ζ Q U)).prod
    let b := max 1 (Fintype.card X : ℝ) * (M+δ)^(Fintype.card (α × β) + 1)
    ∀ (corr : Matrix X X K),
      (((L.map (fun i => raw i * corr)).prod).map ρ - (L.map raw).prod.map ρ).rank ≤
        L.length * (1 - corr).rank ∧
      ∀ i j, ‖ρ ((L.map raw).prod i j)‖ ≤ b^L.length ∧
      ‖ρ ((L.map raw).prod i j) - eval x (MvPolynomial.map ρ (poly i j))‖ ≤
      (L.length : ℝ) * (δ * (Fintype.card (α × β) : ℝ) * (M+δ)^Fintype.card (α × β)) * b^L.length := by
  intro X raw poly b corr
  letI : Algebra K F := ρ.toAlgebra
  let B := fun a => (Z₀ a).map ρ
  have em := physicalLetter_map P₀ full m J J₀ letter s Z₀ w χ ζ Q ρ
  have er := physical_word_replacement P₀ full m J J₀ letter s Z₀ w χ ζ Q ρ B
    (r := 0) (by intro a; simp [B]) corr L
  have h := physicalWordApprox P₀ full m J J₀ letter s Z₀ w χ ζ Q U x B L
    (hM.trans (le_add_of_nonneg_right hδ)) hδ
    (fun l hl he r i j => ⟨add_le_add_left (hU l hl he r i j).1 δ, (hU l hl he r i j).2.2⟩)
    (fun l hl he i j => (hm l hl he i j).trans (le_add_of_nonneg_right hδ))
  have ew : (L.map (localPhysicalLetter P₀ full m J J₀ letter s Z₀ w χ ζ Q ρ B)).prod =
      (L.map raw).prod.map ρ := by
    unfold B
    rw [em, polyWordMap]
  rw [ew] at er
  refine ⟨by simpa only [mul_zero, zero_mul, zero_add] using er, ?_⟩
  intro i j
  have hh := h i j
  rw [show algebraMap K F = ρ from rfl, ew] at hh
  exact hh

end Q484.Upper
