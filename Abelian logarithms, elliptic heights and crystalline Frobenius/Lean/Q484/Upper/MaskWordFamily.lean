import Q484.General.MaskPolynomial
import Q484.Upper.PolyAssemblyL1
import Q484.Upper.PolyFamilyJoint
import Q484.Local.EnvelopeIdeal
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
    (corr : Matrix (Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀)))
      (Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))) K)

open MvPolynomial
variable {V T : Type} [Fintype V]
    (U : T → Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V K))

theorem maskWordFamily (n degree : ℕ) {B H : ℝ} (hB : 1 ≤ B)
    (hd : ∀ v l, (letter l).isLeft = true → ∀ r i j, (U v (l,r) i j).totalDegree ≤ degree)
    (hA : ∀ (τ : K →ₐ[ℚ] ℂ) v l, (letter l).isLeft = true → ∀ r i j e,
      ‖τ ((U v (l,r) i j).coeff e)‖ ≤ B)
    (hm : ∀ (τ : K →ₐ[ℚ] ℂ) l, (letter l).isLeft = false → ∀ i j,
      ‖τ ((letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l * corr) i j)‖ ≤ B)
    (henv : jointEnvelope (fun z =>
      (∃ v l, (letter l).isLeft = true ∧ ∃ r i j e, (U v (l,r) i j).coeff e = z) ∨
      (∃ l, (letter l).isLeft = false ∧ ∃ i j, (letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l * corr) i j = z)) H) :
    let X := Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))
    let Y := Fintype.card (α × β)
    let terms := fun v => maskPolynomial P₀ full m J J₀ letter s Z₀ w χ ζ Q corr (U v)
    let mass := max 1 (Fintype.card X : ℝ) * (((Y * degree : ℕ) : ℝ) + 1)^Fintype.card V *
        max B ((((degree:ℝ)+1)^Fintype.card V * B)^Y)
    let deg := n * (Y * degree)
    jointEnvelope (fun z => ∃ v : T, ∃ L : List Ξ, L.length ≤ n ∧
      ∃ i j e, ((L.map (terms v)).prod i j).coeff e = z)
      (n * ((max 1 Y : ℕ) * (H + Real.log (((degree : ℝ)+1)^Fintype.card V)) +
        Real.log (max 1 (Fintype.card X : ℝ) * (((Y * degree : ℕ) : ℝ)+1)^Fintype.card V))) ∧
    ∀ v (L : List Ξ), L.length ≤ n → ∀ i j,
      let p := (L.map (terms v)).prod i j
      p.totalDegree ≤ deg ∧ ∀ τ : K →ₐ[ℚ] ℂ, ∑ e ∈ p.support, ‖τ (p.coeff e)‖ ≤
        ((deg:ℝ)+1)^Fintype.card V * mass^n := by
  intro X Y terms mass deg
  let left := fun l => (letter l).isLeft
  let key := fun i : X => (i.1,i.2.1.1)
  let row := fun (i : X) r => (i.2.2 r,i.2.1.2 r)
  let mask := fun l => (letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l * corr)
  refine ⟨polyFamilyJoint left key row U mask n hd henv,?_⟩
  intro v L hL i j p
  have hd' := fun l (_ : l ∈ L) => hd v l
  have hd₁ : L.length * (Y * degree) ≤ deg := Nat.mul_le_mul_right _ hL
  refine ⟨(polyAssemblyDegree left key row (U v) mask L hd' i j).trans hd₁,?_⟩
  intro τ
  have h := polyAssemblyL1 τ left key row (U v) mask L hB hd'
    (fun l _ => hA τ v l) (fun l _ => hm τ l) hd₁ i j
  have hmass : 1 ≤ mass := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ (by simp; positivity)))
    (hB.trans (le_max_left _ _))
  exact h.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hmass hL) (by positivity))

end Q484.Upper
