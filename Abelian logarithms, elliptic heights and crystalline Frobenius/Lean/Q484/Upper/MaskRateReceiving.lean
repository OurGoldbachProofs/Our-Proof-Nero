import Q484.Upper.MaskWordReceiving
import Q484.Upper.MaskShiftMul
import Q484.PositiveSection.LetterRates
noncomputable section
namespace Q484.Upper
open Q484.Smooth Q484.Local Q484.General Q484.Compression Q484.Corners
open scoped Classical
set_option maxHeartbeats 4200000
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
variable {V F : Type} [Field F] [NumberField F] [Algebra F K]


local notation "X₀" => (Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀)))


open Q484.PositiveSection Q484.Division NumberField IsDedekindDomain

theorem maskRateReceiving
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 F)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (v : ↥(primesOverFinset place (𝓞 K)))
    (corr : Matrix X₀ X₀ K)
    (U₀ : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (U : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V K))
    (x : V → receiveField K p place v) (L : List Ξ) {M₁ δ budget : ℝ} (hδ : 0 ≤ δ)
    (hcorr : corr = globalBlocks (fun _ : Subtype P₀ =>
      globalShiftJointField (RetainedBox full m J) (fun _ : α × β => U₀)))
    (hRate : letterRates p place budget
      (fun l => letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l * corr))
    (hU : ∀ l ∈ L, (letter l).isLeft = true → ∀ r i j,
      localPair M₁ δ (algebraMap K (receiveField K p place v) ((Z₀ (l,r) * U₀) i j))
        (eval x (MvPolynomial.map (algebraMap K (receiveField K p place v)) (U (l,r) i j)))) :
    let ρ := algebraMap K (receiveField K p place v)
    let M := max 1 (max M₁ ((2:ℝ)^budget))
    let raw := fun l => letterBlocks P₀ full m J J₀ letter s Z₀ w χ ζ Q l * corr
    let poly := (L.map (maskPolynomial P₀ full m J J₀ letter s Z₀ w χ ζ Q corr U)).prod
    let b := max 1 (Fintype.card X₀ : ℝ) * M^(Fintype.card (α × β) + 1)
    ∀ i j, localPair (b^L.length)
      ((L.length : ℝ) * (δ * (Fintype.card (α × β) : ℝ) * M^Fintype.card (α × β)) * b^L.length)
      (ρ ((L.map raw).prod i j)) (eval x (MvPolynomial.map ρ (poly i j))) := by
  intro ρ M raw poly b
  have h₁ : M₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : (2:ℝ)^budget ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine maskWordReceiving P₀ full m J J₀ letter s Z₀ w χ ζ Q corr U₀ U ρ x L
    (M := M) (le_max_left _ _) hδ ?_ ?_ ?_
  · rw [hcorr]
    exact maskShiftMul P₀ full m J J₀ letter s Z₀ w χ ζ Q U₀
  · intro l hl he r i j
    obtain ⟨ha,hb,hd⟩ := hU l hl he r i j
    exact ⟨ha.trans h₁,hb.trans h₁,hd⟩
  · intro l _ _ i j
    exact (hRate.1 v l i j).trans h₂

end Q484.Upper
