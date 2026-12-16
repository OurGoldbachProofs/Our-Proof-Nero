import Q484.General.DualNodeFiber
import Q484.General.NodeLiftCost
import Q484.General.NodeLossBudget
import Q484.General.PhysicalNodeBlocks
namespace Q484.General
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
theorem moving_node_family [Nonempty α] [Nonempty β] {L : Type} [Field L] [Algebra L K] [Algebra L ℂ] {size : ℕ}
    (places : Finset (Ideal (𝓞 K)))
    (π : Ideal (𝓞 K) → Equiv.Perm (JetIndex d J₀ × G))
    (raw : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V K))
    (corr : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (lift : Ideal (𝓞 K) → Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (e : Ideal (𝓞 K) → G ≃* G) (hπ : ∀ v ∈ places, ∀ j b, π v (j,b) = (j,e v b))
    (F : ↥places → Type) [∀ v, Field (F v)] (ρ : ∀ v, K →+* F v)
    (original : ∀ v, Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (F v))
    {bad n b c : ℕ} (hn : 0 < n)
    (hl : ∀ v : ↥places, ∀ i, ((lift v.val i).map (ρ v)).rank ≤
      ((Z₀ i).map (ρ v) - original v i).rank + (1 - corr).rank)
    (ho : ∀ v i, ((Z₀ i).map (ρ v) - original v i).rank ≤ bad)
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
    (∀ v ∈ places, ∀ (node : V → Fin size) (φ : K →ₐ[L] ℂ),
      ∀ r', r' ≤ Fintype.card X / (2 * stage^500) →
      OrbitFiber (m₂:=m₂) (letterBlocks P₀ full m J J₀ letter s
        (fun i => (raw i).map (eval (fun i => ((node i).val : K)))) (w (fun i => ((node i).val : K)))
        (fun a i => (χ a i).comp (e v).symm.toMonoidHom) ζ Q)
        φ.toRingHom encode Y A I stage r' x bound B₁ b₁ ε) →
    ∀ v ∈ places, ∀ (node : V → Fin size) (φ : K →ₐ[L] ℂ),
      OrbitFiber (m₂:=m₂) (fun l => (P (fun i => ((node i).val : K)) (U v) l).map (eval (fun i => ((node i).val : K))))
        φ.toRingHom encode Y A I stage r₁ x bound B₁ b₁ ε := by
  intro X U P hr hscale fiber v hv node φ
  let w := w (fun i => ((node i).val : K))
  let v₀ : ↥places := ⟨v,hv⟩
  obtain ⟨hlift,hcost⟩ := node_lift_cost (Subtype P₀) (RetainedBox full m J) (α × β) G d J₀
    (ρ v₀) (lift v) corr (fun i => (hl v₀ i).trans (Nat.add_le_add_right (ho v₀ i) _)) hc hb
  refine dual_node_fiber P₀ full m J J₀ letter s Z₀ w χ ζ Q φ.toRingHom
    (fun i => ((node i).val : K)) (π v) raw corr (lift v) (e v)
    (hπ v hv) hlift encode hstage hsize ?_
  have he : (fun l => (physicalPolynomial P₀ full m J J₀ letter s Z₀ w
      (fun a i => (χ a i).comp (e v).symm.toMonoidHom) ζ Q raw l).map
      (eval (fun i => ((node i).val : K)))) =
      letterBlocks P₀ full m J J₀ letter s
        (fun i => (raw i).map (eval (fun i => ((node i).val : K)))) w
        (fun a i => (χ a i).comp (e v).symm.toMonoidHom) ζ Q := by
    funext l
    rw [physical_node_eval]
    unfold localPhysicalLetter letterBlocks
    cases letter l <;> rfl
  rw [he]
  exact fiber v hv node φ _ (node_loss_budget hn hstage hr hcost hscale)
end Q484.General


