import Q484.Upper.PolyPhysicalReceiving
import Q484.Upper.PolyMaskReceiving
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

open scoped NumberField

theorem physicalWordRestricted
    (U : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V K))
    (ρ : K →+* F) (x : V → F) (L : List Ξ) {M δ : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ l ∈ L, (letter l).isLeft = true → ∀ r i j, localPair M δ (ρ (Z₀ (l,r) i j)) (eval x (MvPolynomial.map ρ (U (l,r) i j))))
    (h : ∀ y : 𝓞 K, ‖ρ (algebraMap (𝓞 K) K y)‖ ≤ 1)
    (hs : ∀ l, s l = 1 ∨ s l = -1)
    (hden : ∀ i j, ((1 : ℕ) : K) * w i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (w i j)‖ ≤ 1)
    (hχ : ∀ r, Function.Injective (χ r)) (hζ : ζ ^ N = 1) :
    let t := J + full.card * (m-1)
    let den := Fintype.card (α × β → G) * t.factorial
    let bound := max 1 (max M ‖ρ (den : K)‖⁻¹)
    let X := Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))
    let raw := letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q
    let poly := (L.map (physicalPolynomial P₀ full m J J₀ letter s Z₀ w χ ζ Q U)).prod
    let b := max 1 (Fintype.card X : ℝ) * (bound+δ)^(Fintype.card (α × β) + 1)
    ∀ (corr : Matrix X X K),
      (((L.map (fun i => raw i * corr)).prod).map ρ - (L.map raw).prod.map ρ).rank ≤
        L.length * (1 - corr).rank ∧
      ∀ i j, ‖ρ ((L.map raw).prod i j)‖ ≤ b^L.length ∧
      ‖ρ ((L.map raw).prod i j) - eval x (MvPolynomial.map ρ (poly i j))‖ ≤
      (L.length : ℝ) * (δ * (Fintype.card (α × β) : ℝ) * (bound+δ)^Fintype.card (α × β)) * b^L.length := by
  intro t den bound
  have hm := physicalMaskReceiving P₀ full m J J₀ letter s Z₀ w χ ζ Q ρ h L
    (fun l _ _ => hs l) hden hall hχ hζ
  have hM : M ≤ bound := (le_max_left _ _).trans (le_max_right _ _)
  refine physicalWordReceiving P₀ full m J J₀ letter s Z₀ w χ ζ Q U ρ x L
    (M := bound) (le_max_left _ _) hδ ?_ ?_
  · intro l hl he r i j
    obtain ⟨ha,hb,hc⟩ := hU l hl he r i j
    exact ⟨ha.trans hM,hb.trans hM,hc⟩
  · intro l hl he i j
    exact (hm l hl he i j).trans ((le_max_right M _).trans (le_max_right _ _))

end Q484.Upper

