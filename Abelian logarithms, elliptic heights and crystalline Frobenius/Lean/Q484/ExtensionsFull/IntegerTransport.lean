import Q484.General.MovingBlockDirect

namespace Q484.ExtensionsFull
open Q484.General
open Q484.Smooth Q484.Local Q484.Upper Q484.Compression Q484.Corners
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {V α β σ K G Ξ : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype σ] [DecidableEq σ] [Field K] [NumberField K]
    [Group G] [Fintype G] [DecidableEq G] {d N k : ℕ} [NeZero N]
    (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (full : Finset σ) (m J J₀ : ℕ) (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (s : Ξ → ℤ)
    (Z₀ : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (w : (V → K) → ↥(allSelections α (β × Fin d)) → σ → K)
    (χ : α × β → G → G →* Kˣ) (ζ : K) (Q : α × β → G → Fin d → ZMod N)

open MvPolynomial

open NumberField
private theorem moving_node_integer [Nonempty α] [Nonempty β] {L : Type} [Field L] [Algebra L K] [Algebra L ℂ] {size : ℕ}
    (places : Finset (Ideal (𝓞 K)))
    (grid : Ideal (𝓞 K) → V → Fin size → ℤ)
    (reps : Ideal (𝓞 K) → (V → Fin size) → Finset (K →ₐ[L] ℂ))
    (π : Ideal (𝓞 K) → Equiv.Perm (JetIndex d J₀ × G))
    (raw : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V K))
    (corr : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (lift : Ideal (𝓞 K) → Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (e : Ideal (𝓞 K) → G ≃* G) (hπ : ∀ v ∈ places, ∀ j b, π v (j,b) = (j,e v b))
    {bad n b c : ℕ} (hn : 0 < n)
    (hl : ∀ v ∈ places, ∀ i, (lift v i).rank ≤ bad + (1 - corr).rank)
    (hc : (1 - corr).rank * n ≤ 2 * c * Fintype.card (JetIndex d J₀ × G))
    (hb : bad * n ≤ Fintype.card (JetIndex d J₀ × G) * b)
    {Y A I : Type} [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] {stage r₁ t k₁ m₂ : ℕ} {x bound B₁ b₁ ε : ℝ}
    (encode : Fin t × Bool → ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁)) → Ξ)
    (hstage : 1 ≤ stage)
    (hsize : Fintype.card A * Fintype.card I * Fintype.card Y ≤ 2^stage) :
    let X := Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))
    let U := fun v i => waveShear (π v) (raw i) * (waveShear (π v) corr).map C + (lift v i).map C
    let P := fun y => physicalPolynomial (V := V) P₀ full m J J₀ letter s Z₀ (w y) χ ζ Q
    r₁ ≤ Fintype.card X / (4 * stage^500) →
    (waveIndices x).card * (k₁ * (3 * 2^k₁) * (Fintype.card (α × β) * (b + 4*c))) *
      (4 * stage^500) ≤ n →
    (∀ v ∈ places, ∀ (node : V → Fin size) (φ : K →ₐ[L] ℂ), φ ∈ reps v node →
      ∀ r', r' ≤ Fintype.card X / (2 * stage^500) →
      OrbitFiber (m₂:=m₂) (letterBlocks P₀ full m J J₀ letter s
        (fun i => (raw i).map (eval (fun i => (grid v i (node i) : K)))) (w (fun i => (grid v i (node i) : K)))
        (fun a i => (χ a i).comp (e v).symm.toMonoidHom) ζ Q)
        φ.toRingHom encode Y A I stage r' x bound B₁ b₁ ε) →
    ∀ v ∈ places, ∀ (node : V → Fin size) (φ : K →ₐ[L] ℂ), φ ∈ reps v node →
      OrbitFiber (m₂:=m₂) (fun l => (P (fun i => (grid v i (node i) : K)) (U v) l).map (eval (fun i => (grid v i (node i) : K))))
        φ.toRingHom encode Y A I stage r₁ x bound B₁ b₁ ε := by
  intro X U P hr hscale fiber v hv node φ hφ
  let w := w (fun i => (grid v i (node i) : K))

  obtain ⟨hlift,hcost⟩ := node_lift_cost (Subtype P₀) (RetainedBox full m J) (α × β) G d J₀
    (RingHom.id K) (lift v) corr (fun i => hl v hv i) hc hb
  refine dual_node_fiber P₀ full m J J₀ letter s Z₀ w χ ζ Q φ.toRingHom
    (fun i => (grid v i (node i) : K)) (π v) raw corr (lift v) (e v)
    (hπ v hv) hlift encode hstage hsize ?_
  have he : (fun l => (physicalPolynomial P₀ full m J J₀ letter s Z₀ w
      (fun a i => (χ a i).comp (e v).symm.toMonoidHom) ζ Q raw l).map
      (eval (fun i => (grid v i (node i) : K)))) =
      letterBlocks P₀ full m J J₀ letter s
        (fun i => (raw i).map (eval (fun i => (grid v i (node i) : K)))) w
        (fun a i => (χ a i).comp (e v).symm.toMonoidHom) ζ Q := by
    funext l
    rw [physical_node_eval]
    unfold localPhysicalLetter letterBlocks
    cases letter l <;> rfl
  rw [he]
  exact fiber v hv node φ hφ _ (node_loss_budget hn hstage hr hcost hscale)
end Q484.ExtensionsFull




namespace Q484.ExtensionsFull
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
    (Z₀ : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (χ : α × β → G → G →* Kˣ) (ζ : K) (Q : α × β → G → Fin d → ZMod N)

open MvPolynomial
variable {V : Type}
open NumberField
private theorem moving_mask_integer [Nonempty α] [Nonempty β] {L : Type} [Field L] [Algebra L K] [Algebra L ℂ] {size : ℕ}
    (w : (V → K) → ↥(allSelections α (β × Fin d)) → σ → K)
    (Apoly : Ξ → Matrix (Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀)))
      (Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))) (MvPolynomial V K))
    (he : ∀ y l mask, letter l = .inr mask →
      (Apoly l).map (eval y) = letterBlocks P₀ full m J J₀ letter s Z₀ (w y) χ ζ Q l)
    (places : Finset (Ideal (𝓞 K)))
    (grid : Ideal (𝓞 K) → V → Fin size → ℤ)
    (reps : Ideal (𝓞 K) → (V → Fin size) → Finset (K →ₐ[L] ℂ))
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
    (hstage : 1 ≤ stage)
    (hsize : Fintype.card A * Fintype.card I * Fintype.card Y ≤ 2^stage) :
    let X := Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))
    let U := fun v i => waveShear (π v) (raw i) * (waveShear (π v) corr).map C + (lift v i).map C
    let P := movingMaskPolynomial P₀ full m J J₀ letter Apoly maskCorr
    r₁ + (waveIndices x).card * (k₁ * (3 * 2^k₁) * (1 - maskCorr).rank) ≤ Fintype.card X / (4 * stage^500) →
    (waveIndices x).card * (k₁ * (3 * 2^k₁) * (Fintype.card (α × β) * (b + 4*c))) *
      (4 * stage^500) ≤ n →
    (∀ v ∈ places, ∀ (node : V → Fin size) (φ : K →ₐ[L] ℂ), φ ∈ reps v node →
      ∀ r', r' ≤ Fintype.card X / (2 * stage^500) →
      OrbitFiber (m₂:=m₂) (letterBlocks P₀ full m J J₀ letter s
        (fun i => (raw i).map (eval (fun i => (grid v i (node i) : K)))) (w (fun i => (grid v i (node i) : K)))
        (fun a i => (χ a i).comp (e v).symm.toMonoidHom) ζ Q)
        φ.toRingHom encode Y A I stage r' x bound B₁ b₁ ε) →
    ∀ v ∈ places, ∀ (node : V → Fin size) (φ : K →ₐ[L] ℂ), φ ∈ reps v node →
      OrbitFiber (m₂:=m₂) (fun l => (P (U v) l).map (eval (fun i => (grid v i (node i) : K))))
        φ.toRingHom encode Y A I stage r₁ x bound B₁ b₁ ε := by
  intro X U P hr hscale fiber v hv node φ hφ
  let y : V → K := fun i => (grid v i (node i) : K)
  unfold P
  rw [moving_mask_eval P₀ full m J J₀ letter s Z₀ (w y) χ ζ Q Apoly maskCorr (U v) y (he y)]
  have rawFiber := moving_node_integer (L := L) (size := size) (m₂ := m₂)
    (Y := Y) (A := A) (I := I) (x := x) (bound := bound) (B₁ := B₁) (b₁ := b₁) (ε := ε)
    P₀ full m J J₀ letter s Z₀ w χ ζ Q places grid reps π raw corr lift e hπ 
    hn hl hc hb encode hstage hsize hr hscale fiber v hv node φ hφ
  have hw : 0 < (waveIndices x).card := by simp [waveIndices]
  have hvol : (Fintype.card A:ℝ)*Fintype.card I*Fintype.card Y*((stage:ℝ)^500)⁻¹ ≤ ((2^(stage^2):ℕ):ℝ) := by
    have hs : (1:ℝ) ≤ stage := by exact_mod_cast hstage
    refine (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hs))).trans ?_
    exact_mod_cast hsize.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by nlinarith only [hstage] : stage ≤ stage^2))
  refine perturbed_fiber _ (1 - maskCorr).rank ?_ hw hvol rawFiber
  exact fun l => mask_node_rank P₀ full m J J₀ letter s Z₀ (w y) χ ζ Q maskCorr (U v)
    (fun i => (grid v i (node i) : K)) φ.toRingHom l
end Q484.ExtensionsFull



namespace Q484.ExtensionsFull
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
theorem moving_block_integer [Nonempty α] [Nonempty β] {L : Type} [Field L] [Algebra L K] [Algebra L ℂ] {size : ℕ}
    (w : ↥(allSelections α (β × Fin d)) → σ → MvPolynomial V K)
    (places : Finset (Ideal (𝓞 K)))
    (grid : Ideal (𝓞 K) → V → Fin size → ℤ)
    (reps : Ideal (𝓞 K) → (V → Fin size) → Finset (K →ₐ[L] ℂ))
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
    (hstage : 1 ≤ stage)
    (hsize : Fintype.card A * Fintype.card I * Fintype.card Y ≤ 2^stage) :
    let X := Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))
    let U := fun v i => waveShear (π v) (raw i) * (waveShear (π v) corr).map C + (lift v i).map C
    let P := movingMaskPolynomial P₀ full m J J₀ letter (movingBlocks P₀ full m J J₀ s w χ ζ Q) maskCorr
    r₁ + (waveIndices x).card * (k₁ * (3 * 2^k₁) * (1 - maskCorr).rank) ≤ Fintype.card X / (4 * stage^500) →
    (waveIndices x).card * (k₁ * (3 * 2^k₁) * (Fintype.card (α × β) * (b + 4*c))) *
      (4 * stage^500) ≤ n →
    (∀ v ∈ places, ∀ (node : V → Fin size) (φ : K →ₐ[L] ℂ), φ ∈ reps v node →
      ∀ r', r' ≤ Fintype.card X / (2 * stage^500) →
      OrbitFiber (m₂:=m₂) (letterBlocks P₀ full m J J₀ letter s
        (fun i => (raw i).map (eval (fun i => (grid v i (node i) : K)))) (fun a b => eval (fun i => (grid v i (node i) : K)) (w a b))
        (fun a i => (χ a i).comp (e v).symm.toMonoidHom) ζ Q)
        φ.toRingHom encode Y A I stage r' x bound B₁ b₁ ε) →
    ∀ v ∈ places, ∀ (node : V → Fin size) (φ : K →ₐ[L] ℂ), φ ∈ reps v node →
      OrbitFiber (m₂:=m₂) (fun l => (P (U v) l).map (eval (fun i => (grid v i (node i) : K))))
        φ.toRingHom encode Y A I stage r₁ x bound B₁ b₁ ε := by
  exact moving_mask_integer (L := L) (size := size) (m₂ := m₂) (r₁ := r₁)
    (Y := Y) (A := A) (I := I) (x := x) (bound := bound) (B₁ := B₁) (b₁ := b₁) (ε := ε)
    P₀ full m J J₀ letter s (fun _ => 0) χ ζ Q (fun y a b => eval y (w a b))
    (movingBlocks P₀ full m J J₀ s w χ ζ Q)
    (fun y l mask h => movingBlocks_eval P₀ full m J J₀ letter s (fun _ => 0) w χ ζ Q l mask h y)
    places grid reps π raw corr maskCorr lift e hπ  hn hl hc hb encode hstage hsize
end Q484.ExtensionsFull




