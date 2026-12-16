import Q484.General.PermutedFiber
import Q484.General.DualLetterMask
import Q484.General.PhysicalNodeRank
import Q484.General.PerturbedFiber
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
theorem dual_node_fiber (ρ : K →+* ℂ) (y : V → K)
    (π : Equiv.Perm (JetIndex d J₀ × G))
    (raw : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V K))
    (corr : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (lift : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (e : G ≃* G) (hπ : ∀ j b, π (j,b) = (j,e b))
    {r : ℕ} (hl : ∀ i, (lift i).rank ≤ r)
    {Y A I : Type} [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] {stage r₁ t k₁ m₂ : ℕ} {x bound B₁ b₁ ε : ℝ}
    (encode : Fin t × Bool → ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁)) → Ξ)
    (hstage : 1 ≤ stage)
    (hsize : Fintype.card A * Fintype.card I * Fintype.card Y ≤ 2^stage) :
    let loss := Fintype.card (Subtype P₀) * (Fintype.card (RetainedBox full m J) *
        (Fintype.card (α × β) * ((1 - corr).rank + r) * Fintype.card (JetIndex d J₀ × G) ^
          (Fintype.card (α × β) - 1)))
    let U := fun i => waveShear π (raw i) * (waveShear π corr).map C + (lift i).map C
    let P := physicalPolynomial (V := V) P₀ full m J J₀ letter s Z₀ w χ ζ Q
    let P₁ := physicalPolynomial (V := V) P₀ full m J J₀ letter s Z₀ w (fun a i => (χ a i).comp e.symm.toMonoidHom) ζ Q
    OrbitFiber (m₂:=m₂) (fun l => (P₁ raw l).map (eval y)) ρ encode Y A I stage
      (r₁ + (waveIndices x).card * (k₁ * (3 * 2^k₁) * loss)) x bound B₁ b₁ ε →
    OrbitFiber (m₂:=m₂) (fun l => (P U l).map (eval y)) ρ encode Y A I stage
      r₁ x bound B₁ b₁ ε := by
  intro loss U P P₁ fiber
  let σ₀ := polyRegister (Subtype P₀) (RetainedBox full m J) (α × β) π
  have hw : 0 < (waveIndices x).card := by simp [waveIndices]
  have hvol : (Fintype.card A:ℝ)*Fintype.card I*Fintype.card Y*((stage:ℝ)^500)⁻¹ ≤ ((2^(stage^2):ℕ):ℝ) := by
    have hs : (1:ℝ) ≤ stage := by exact_mod_cast hstage
    refine (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hs))).trans ?_
    exact_mod_cast hsize.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by nlinarith only [hstage] : stage ≤ stage^2))
  refine perturbed_fiber _ loss ?_ hw hvol (permuted_fiber σ₀ fiber)
  intro l
  have he : waveShear σ₀ ((P₁ raw l).map (eval y)) =
      (P (fun i => waveShear π (raw i)) l).map (eval y) := by
    unfold P P₁
    rw [physical_node_eval, physical_node_eval]
    unfold localPhysicalLetter
    cases hl' : letter l with
    | inl f => rfl
    | inr mask =>
      have hh := dual_letter_mask P₀ full m J J₀ letter s Z₀ w χ ζ Q π e hπ l mask hl'
      exact hh
  rw [he]
  exact physical_node_rank P₀ full m J J₀ letter s Z₀ w χ ζ Q ρ y π raw corr lift hl l
end Q484.General





