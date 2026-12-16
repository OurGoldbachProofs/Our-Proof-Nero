import Q484.MovingCompare.OrbitPhysicalCoset
import Q484.Upper.CosetDimension
import Q484.MovingCompare.OrbitStream
import Q484.MovingCompare.OrbitWeakRank
import Q484.Compression.AssembleCoset

namespace Q484.MovingCompare
open Q484.Upper Q484.Tensor Q484.Compression Q484.Quant Q484.Smooth Q484.Spectral Q484.Readout
open scoped Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {m s : ℕ}
    {X : Type} [Fintype X] [DecidableEq X]

theorem orbit_sized_coset {Ξ σ D κ W : Type}
    [Fintype σ] [DecidableEq σ] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W]
    {j k M J d₀ N n₀ : ℕ} [NeZero N] {full : Finset σ}
    {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]
    (u : CosetInputs Ξ X D κ W k M J d₀ N full q) (hd₀ : 0 < d₀)
    (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K) (x : ℝ)
    (Z : Ξ → Matrix X X K) (digits : Fin (m*s) × Bool → ℤ → List Ξ)
    (encode : Fin (m*s) × Bool → ((Fin j → ℤ) ⊕ Finset (Fin j)) → Ξ)
    (ha : ∀ t z, ∀ a ∈ digits t z, ∃ l, boundedLetter M l ∧ encode t l = a)
    {R budget precision : ℝ}
    (hM : 4 ≤ M) (hf : full.card ≤ M)
    (hb : u.L₀ ≤ 2^(M^4)) (he : (2:ℝ)^(-(M:ℝ)^4)/3 ≤ u.ε)
    (ha₁ : u.a₁ ≤ 2^(M^4)) (hb₁ : u.b₁ ≤ 2^(M^4))
    (hx : 0 < Fintype.card X) (hX : Fintype.card X ≤ 2^(M^4))
    (B δ C : ℝ) (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (r : ℕ)
    (hsplit : ∀ t l, boundedLetter M l → let a := encode t l
      ∃ L E : Matrix X X ℂ, (Z a).map (orbitEmbedding τ g) = u.U₀ a + L + E ∧
      L.rank ≤ r ∧ (∀ j y, ‖u.U₀ a j y‖ ≤ B) ∧ ∀ j y, ‖E j y‖ ≤ δ)
    (hblock : ∀ t l, boundedLetter M l → ∀ b j y, ‖u.M (encode t l) b j y‖ ≤ C)
    (hcost : ∀ t l, boundedLetter M l → u.cost (encode t l) ≤ ⌊(Fintype.card X:ℝ)/R^3⌋₊)
    (corr : Matrix X X K) {cap power : ℕ} {B₁ : ℝ} (hpower : 3 ≤ power)
    (hR : 1 ≤ R) (hpos : 0 ≤ B₁)
    (hr : (r:ℝ)*R^3 ≤ Fintype.card X)
    (hcorr : ((1-corr).rank:ℝ)*R^power ≤ Fintype.card X*B₁)
    {a stage rank : ℕ} (hp : 0 ≤ precision)
    (hC : 0 ≤ C) (hblockSize : C ≤ 2^budget)
    (hsize : B+δ ≤ 2^budget) (herr : δ ≤ 2^(-(7/4:ℝ)*precision))
    (hlen : ∀ t z, (digits t z).length ≤ j*(3*2^j)) :
    let height := precision + 3*(M:ℝ)^10
    let A := (↥full → AddChar (faceBox (fun i => N*q i)) ℂ) × (↥full → D)
    let I := ↥full → Fin (tileRows d₀ (∏ i, q i))
    let H := JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))
    let pad := Fintype.card ((H × A) × I) - Fintype.card X
    (∀ {Ω : Type} (word : List Ω) (model size : Ω → ℕ),
      (∀ a ∈ word, (model a:ℝ)*R^3 ≤ Fintype.card X*(1+B₁)) →
      (∀ a ∈ word, (size a:ℝ)*R^3 ≤ Fintype.card X*(1+B₁)) →
      (word.length:ℝ) ≤ ((j*(3*2^j):ℕ):ℝ)*R →
      (word.map model).sum ≤ cap ∧ ((if word.isEmpty then pad else 0)+(word.map size).sum) ≤ cap) →
    LetterVolume (m*s) a stage (Fintype.card A) (Fintype.card I)
      (Fintype.card H) (rank + (waveIndices x).card * (cap+cap)) →
    ∃ v : OrbitLetters τ g x (fun a => Z a * corr) digits,
      0 ≤ v.U ∧ v.U ≤ 2^(height/3) ∧ 0 ≤ v.V ∧ v.V ≤ 2^(height/3) ∧
      0 ≤ v.matrixSize ∧ v.matrixSize ≤ 2^budget ∧ v.digitSize ≤ 2^budget ∧
      v.digitError ≤ 2^(-(7/4:ℝ)*precision) ∧
      (∀ t z, ((digits t z).map fun a => (v.error a).rank).sum ≤ cap ∧
        (if (digits t z).isEmpty then Fintype.card ((v.H × v.A) × v.I) - Fintype.card X else 0) +
          ((digits t z).map v.cost).sum ≤ cap) ∧
      LetterVolume (m*s) a stage (Fintype.card v.A) (Fintype.card v.I)
        (Fintype.card v.H) (rank + (waveIndices x).card * (cap+cap)) := by
  intro height
  have hM' : M ≤ M^2 := le_self_pow₀ (by omega) (by decide)
  have hb' := cosetBoundPoly u hM hM' hf (by norm_num : (10:ℝ) ≤ ((10:ℕ):ℝ)) hb he ha₁ hb₁ hx hX
  rw [Real.rpow_natCast] at hb'
  have hbound : (2:ℝ)^((M:ℝ)^10) ≤ 2^(height/3) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    unfold height
    linarith only [hp]
  have hc : (⌊(Fintype.card X:ℝ)/R^3⌋₊:ℝ)*R^3 ≤ Fintype.card X := by
    apply (le_div_iff₀ (by positivity : 0 < R^3)).mp
    exact Nat.floor_le (by positivity)
  exact orbit_physical_coset u hd₀ τ g x Z digits encode ha _ B δ C hb' hB hδ r _
    hsplit hblock hcost corr hpower hR hpos hr hc hcorr (by positivity) hbound hC hblockSize
    hsize herr hlen

end Q484.MovingCompare
