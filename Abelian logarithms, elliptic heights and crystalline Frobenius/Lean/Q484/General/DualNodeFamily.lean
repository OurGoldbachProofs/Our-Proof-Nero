import Q484.General.DualNodeFiber
namespace Q484.General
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
    (w : ↥(allSelections α (β × Fin d)) → σ → K)
    (χ : α × β → G → G →* Kˣ) (ζ : K) (Q : α × β → G → Fin d → ZMod N)

open MvPolynomial
variable {V : Type}
open NumberField
theorem dual_node_family {L : Type} [Field L] [Algebra L K] [Algebra L ℂ] {size : ℕ}
    (places : Finset (Ideal (𝓞 K)))
    (π : Ideal (𝓞 K) → Equiv.Perm (JetIndex d J₀ × G))
    (raw : Ideal (𝓞 K) → Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V K))
    (corr : Ideal (𝓞 K) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (lift : Ideal (𝓞 K) → Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (e : Ideal (𝓞 K) → G ≃* G) (hπ : ∀ v ∈ places, ∀ j b, π v (j,b) = (j,e v b))
    (r : Ideal (𝓞 K) → ℕ) (hl : ∀ v ∈ places, ∀ i, (lift v i).rank ≤ r v)
    {Y A I : Type} [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] {stage r₁ t k₁ m₂ : ℕ} {x bound B₁ b₁ ε : ℝ}
    (encode : Fin t × Bool → ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁)) → Ξ)
    (hstage : 1 ≤ stage)
    (hsize : Fintype.card A * Fintype.card I * Fintype.card Y ≤ 2^stage) :
    let loss := fun v => Fintype.card (Subtype P₀) * (Fintype.card (RetainedBox full m J) *
        (Fintype.card (α × β) * ((1 - corr v).rank + r v) * Fintype.card (JetIndex d J₀ × G) ^
          (Fintype.card (α × β) - 1)))
    let U := fun v i => waveShear (π v) (raw v i) * (waveShear (π v) (corr v)).map C + (lift v i).map C
    let P := physicalPolynomial (V := V) P₀ full m J J₀ letter s Z₀ w χ ζ Q
    let P₁ := fun v => physicalPolynomial (V := V) P₀ full m J J₀ letter s Z₀ w (fun a i => (χ a i).comp (e v).symm.toMonoidHom) ζ Q
    (∀ v ∈ places, ∀ (node : V → Fin size) (φ : K →ₐ[L] ℂ),
      OrbitFiber (m₂:=m₂) (fun l => (P₁ v (raw v) l).map (eval (fun i => ((node i).val : K))))
        φ.toRingHom encode Y A I stage
        (r₁ + (waveIndices x).card * (k₁ * (3 * 2^k₁) * loss v)) x bound B₁ b₁ ε) →
    ∀ v ∈ places, ∀ (node : V → Fin size) (φ : K →ₐ[L] ℂ),
      OrbitFiber (m₂:=m₂) (fun l => (P (U v) l).map (eval (fun i => ((node i).val : K))))
        φ.toRingHom encode Y A I stage r₁ x bound B₁ b₁ ε := by
  intro loss U P P₁ fiber v hv node φ
  exact dual_node_fiber P₀ full m J J₀ letter s Z₀ w χ ζ Q φ.toRingHom
    (fun i => ((node i).val : K)) (π v) (raw v) (corr v) (lift v) (e v)
    (hπ v hv) (hl v hv) encode hstage hsize (fiber v hv node φ)
end Q484.General
