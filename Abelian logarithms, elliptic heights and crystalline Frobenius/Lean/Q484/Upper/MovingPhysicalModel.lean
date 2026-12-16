import Q484.General.MovingBlockDirect
import Q484.Upper.PhysicalModel
namespace Q484.Upper
open Q484.General
open Q484.Smooth Q484.Local Q484.Upper Q484.Compression Q484.Corners
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {α β σ K G Ξ : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype σ] [DecidableEq σ] [Field K] [NumberField K]
    [Group G] [Fintype G] [DecidableEq G] {d N k : ℕ} [NeZero N]
    (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (full : Finset σ) (m J J₀ : ℕ) (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (s : Ξ → ℤ)

    (χ : α × β → G → G →* Kˣ) (ζ : K) (Q : α × β → G → Fin d → ZMod N)

open MvPolynomial
variable {V : Type}
open NumberField
theorem movingPhysicalModel [Nonempty α] [Nonempty β] {L : Type} [Field L] [Algebra L K] [Algebra L ℂ] {size : ℕ}
    (w : ↥(allSelections α (β × Fin d)) → σ → MvPolynomial V K)
    (places : Finset (Ideal (𝓞 K)))
    (π : Ideal (𝓞 K) → Equiv.Perm (JetIndex d J₀ × G))
    (raw : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V K))
    (corr : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (maskCorr : Matrix (Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀)))
      (Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))) K)
    (lift : Ideal (𝓞 K) → Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (e : Ideal (𝓞 K) → G ≃* G) (hπ : ∀ v ∈ places, ∀ j b, π v (j,b) = (j,e v b))
    {bad n b c : ℕ} (hn : 0 < n)
    (hl : ∀ v ∈ places, ∀ i, (lift v i).rank ≤ bad + (1 - corr).rank)
    (hc : (1 - corr).rank * n ≤ 2 * c * Fintype.card (JetIndex d J₀ × G))
    (hb : bad * n ≤ Fintype.card (JetIndex d J₀ × G) * b)
    {Y A I : Type} [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] {stage r₁ t k₁ m₂ : ℕ} {x bound B₁ b₁ ε : ℝ}
    (encode : Fin t × Bool → ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁)) → Ξ)
    {degree : ℕ} {coeffMass : ℝ} (hstage : 1 ≤ stage)
    (hsize : Fintype.card A * Fintype.card I * Fintype.card Y ≤ 2^stage) :
    let X := Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))
    let U := fun v i => waveShear (π v) (raw i) * (waveShear (π v) corr).map C + (lift v i).map C
    let P := movingMaskPolynomial P₀ full m J J₀ letter (movingBlocks P₀ full m J J₀ s w χ ζ Q) maskCorr
    r₁ + (waveIndices x).card * (k₁ * (3 * 2^k₁) * (1 - maskCorr).rank) ≤ Fintype.card X / (4 * stage^500) →
    (waveIndices x).card * (k₁ * (3 * 2^k₁) * (Fintype.card (α × β) * (b + 4*c))) *
      (4 * stage^500) ≤ n →
    (∀ v ∈ places, ∀ (node : V → Fin size) (φ : K →ₐ[L] ℂ),
      ∀ r', r' ≤ Fintype.card X / (2 * stage^500) →
      OrbitFiber (m₂:=m₂) (letterBlocks P₀ full m J J₀ letter s
        (fun i => (raw i).map (eval (fun i => ((node i).val : K)))) (fun a b => eval (fun i => ((node i).val : K)) (w a b))
        (fun a i => (χ a i).comp (e v).symm.toMonoidHom) ζ Q)
        φ.toRingHom encode Y A I stage r' x bound B₁ b₁ ε) →
    (∀ v ∈ places, ∀ (L₀ : List Ξ), L₀.length ≤ k₁ * (3 * 2^k₁) → ∀ i j,
      let p := (L₀.map (P (U v))).prod i j
      p.totalDegree ≤ degree ∧ ∀ τ : K →ₐ[ℚ] ℂ, ∑ e ∈ p.support, ‖τ (p.coeff e)‖ ≤ coeffMass) →
    PhysicalModel places (fun v => P (U v)) k₁ degree coeffMass ∧
    ∀ v ∈ places, ∀ (node : V → Fin size) (φ : K →ₐ[L] ℂ),
      OrbitFiber (m₂:=m₂) (fun l => (P (U v) l).map (eval (fun i => ((node i).val : K))))
        φ.toRingHom encode Y A I stage r₁ x bound B₁ b₁ ε := by
  intro X U P hr hscale fiber hfamily
  constructor
  · exact physicalModel places (fun v => P (U v)) k₁ degree coeffMass hfamily
  · exact moving_block_direct (L := L) (size := size) (m₂ := m₂) (r₁ := r₁)
      (Y := Y) (A := A) (I := I) (x := x) (bound := bound) (B₁ := B₁) (b₁ := b₁) (ε := ε)
      P₀ full m J J₀ letter s χ ζ Q w places π raw corr maskCorr lift e hπ
      hn hl hc hb encode hstage hsize hr hscale fiber
end Q484.Upper
#print axioms Q484.Upper.movingPhysicalModel
