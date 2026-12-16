import Q484.PositiveSection.MovingBlocksBounds
import Q484.PositiveSection.MovingWordFamily
import Q484.PositiveSection.MovingMaskJoint
import Q484.General.MovingBlockDegree
import Q484.General.MovingMaskPolynomial

namespace Q484.PositiveSection
open Q484.General Q484.Smooth Q484.Compression Q484.Corners Q484.Upper
open NumberField Q484.Local MvPolynomial
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 6200000

variable {α β σ K G Ξ V : Type} [Fintype V] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype σ] [DecidableEq σ] [Field K] [NumberField K]
    [Group G] [Fintype G] [DecidableEq G] {d N k : ℕ} [NeZero N]
    (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (full : Finset σ) (m J J₀ : ℕ)
    (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k)) (s : Ξ → ℤ)
    (w : ↥(allSelections α (β × Fin d)) → σ → MvPolynomial V K)
    (χ : α × β → G → G →* Kˣ) (ζ : K) (Q : α × β → G → Fin d → ZMod N)

theorem movingWordInputs [Nonempty α] [Nonempty β] {T : Type}
    (U : T → Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V K))
    (n degree : ℕ) {B₀ H₀ : ℝ}
    (hd : ∀ v u i j, (U v u i j).totalDegree ≤ degree)
    (a : InfinitePlace K → ℝ)
    (hA : ∀ (τ : InfinitePlace K) v u i j e, ‖τ.embedding ((U v u i j).coeff e)‖ ≤ a τ)
    (hmax : ∀ τ, a τ ≤ B₀)
    (henv : jointEnvelope (fun z => ∃ v u i j e, (U v u i j).coeff e = z) H₀)
    (hs : ∀ l, s l = 1 ∨ s l = -1)
    (c D : ℕ) (b : ℝ) (hc : 0 < c) (hb : 0 ≤ b)
    (hden : ∀ i j a, (c : K) * (w i j).coeff a ∈ (integralClosure ℤ K).toSubring)
    (hdw : ∀ i j, (w i j).totalDegree ≤ D)
    (hall : ∀ (τ : K →+* ℂ) i j a, ‖τ ((w i j).coeff a)‖ ≤ b)
    (hχ : ∀ r, Function.Injective (χ r)) (hζ : ζ ^ N = 1)
    (hdeg : (J + full.card * (m-1))*D ≤ degree)
    (corr : Matrix (Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀)))
      (Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))) K)
    (E : Ideal (𝓞 K)) (hE : E ≠ ⊥) (Hcorr : ℝ)
    (hclear : ∀ i j, IdealClears E (corr i j))
    (hbound : ∀ (τ : K →+* ℂ) i j, ‖τ (corr i j)‖ ≤ Hcorr) :
    let t := J + full.card * (m-1)
    let den := Fintype.card (α × β → G) * (c^t * t.factorial)
    let M := (1 + ((D:ℝ)+1)^Fintype.card V * (Fintype.card ↥(allSelections α (β × Fin d)) *
        (Fintype.card σ : ℝ) * b * (1 + J₀ : ℝ)^Fintype.card (α × β))) ^ t
    let X := Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))
    let Y := Fintype.card (α × β)
    let B₁ := Fintype.card X * M * Hcorr
    let B := max 1 (max B₀ B₁)
    let H := H₀ + (Real.log den + normalizedLogNorm E + Real.log (max 1 B₁))
    let terms := fun v => movingMaskPolynomial P₀ full m J J₀ letter
      (movingBlocks P₀ full m J J₀ s w χ ζ Q) corr (U v)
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
  intro t den M X Y B₁ B H terms mass deg
  let mask := movingBlocks P₀ full m J J₀ s w χ ζ Q
  have hp := fun l => movingBlocksBounds P₀ full m J J₀ s w χ ζ Q l (hs l)
    c D b hb hden hdw hall hχ hζ
  have hpos : 0 < den := Nat.mul_pos Fintype.card_pos (Nat.mul_pos (pow_pos hc _) (Nat.factorial_pos _))
  obtain ⟨he,hm,hmd⟩ := movingMaskJoint mask corr den E hpos hE M Hcorr degree
    (fun l => (hp l).1) (fun τ l => (hp l).2 τ)
    (fun l i j => (movingBlocks_degree P₀ full m J J₀ s w χ ζ Q D hdw l i j).trans hdeg)
    hclear hbound
  exact movingWordFamily (fun l => (letter l).isLeft) (fun i : X => (i.1,i.2.1.1))
    (fun (i : X) r => (i.2.2 r,i.2.1.2 r)) U (fun l => mask l * corr.map C)
    n degree hd a hA hmax henv he hm hmd

#print axioms movingWordInputs
end Q484.PositiveSection
