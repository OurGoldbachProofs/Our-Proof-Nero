import Q484.Upper.PhysicalModel
import Q484.Upper.PolyPhysicalInputs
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

open MvPolynomial NumberField
def PhysicalCertificates (power : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (places : Finset (Ideal (𝓞 K)))
    (U : ↥places → Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V K))
    (degree : ℕ) {B₀ H₀ : ℝ}
    (hd : ∀ v u i j, (U v u i j).totalDegree ≤ degree)
    (a : InfinitePlace K → ℝ)
    (hA : ∀ (τ : InfinitePlace K) v u i j e, ‖τ.embedding ((U v u i j).coeff e)‖ ≤ a τ)
    (hmax : ∀ τ, a τ ≤ B₀)
    (henv : jointEnvelope (fun z => ∃ v u i j e, (U v u i j).coeff e = z) H₀),
    let n := power * (3 * 2^power)
    let t := J + full.card * (m-1)
    let den := Fintype.card (α × β → G) * t.factorial
    let b := (1 + Fintype.card ↥(allSelections α (β × Fin d)) * (Fintype.card σ : ℝ) *
      (1 + J₀ : ℝ)^Fintype.card (α × β)) ^ t
    let B := max 1 (max B₀ b)
    let H := H₀ + (Real.log den + Real.log (max 1 b))
    let X := Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))
    let Y := Fintype.card (α × β)
    let letters := fun v : Ideal (𝓞 K) => physicalPolynomial P₀ full m J J₀ letter s Z₀ w χ ζ Q
      (if hv : v ∈ places then U ⟨v,hv⟩ else 0)
    let mass := max 1 (Fintype.card X : ℝ) * (((Y * degree : ℕ) : ℝ) + 1)^Fintype.card V *
        max B ((((degree:ℝ)+1)^Fintype.card V * B)^Y)
    let deg := n * (Y * degree)
    PhysicalModel places letters power deg (((deg:ℝ)+1)^Fintype.card V * mass^n) ∧
    ∃ D : Ideal (𝓞 K), D ≠ ⊥ ∧
      normalizedLogNorm D ≤
        n * ((max 1 Y : ℕ) * (H + Real.log (((degree : ℝ)+1)^Fintype.card V)) +
          Real.log (max 1 (Fintype.card X : ℝ) * (((Y * degree : ℕ) : ℝ)+1)^Fintype.card V)) ∧
      ∀ v ∈ places, ∀ L : List Ξ, L.length ≤ n → ∀ i j e,
        IdealClears D (((L.map (letters v)).prod i j).coeff e)

theorem physicalCertificates (power : ℕ)
    (hs : ∀ l, s l = 1 ∨ s l = -1)
    (hden : ∀ i j, ((1 : ℕ) : K) * w i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (w i j)‖ ≤ 1)
    (hχ : ∀ r, Function.Injective (χ r)) (hζ : ζ ^ N = 1) :
    PhysicalCertificates P₀ full m J J₀ letter s Z₀ w χ ζ Q power := by
  intro V _ places U degree B₀ H₀ hd a hA hmax henv n t den b B H X Y letters mass deg
  obtain ⟨he,hdg⟩ := physicalWordInputs P₀ full m J J₀ letter s Z₀ w χ ζ Q U n degree
    hd a hA hmax henv hs hden hall hχ hζ
  obtain ⟨D,hD,hc,hclear⟩ := jointEnvelope.ideal he
  refine ⟨physicalModel places letters power deg _ ?_,D,hD,hc,?_⟩
  · intro v hv L hL i j
    simp only [letters, dif_pos hv]
    exact hdg ⟨v,hv⟩ L hL i j
  · intro v hv L hL i j e
    simp only [letters, dif_pos hv]
    exact hclear _ ⟨⟨v,hv⟩,L,hL,i,j,e,rfl⟩

end Q484.Upper
