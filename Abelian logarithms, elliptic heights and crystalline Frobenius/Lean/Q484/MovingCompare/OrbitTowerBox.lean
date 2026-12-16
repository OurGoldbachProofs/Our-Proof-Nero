import Q484.MovingCompare.OrbitPrecision
import Q484.MovingCompare.OrbitSizedBox
import Q484.MovingCompare.OrbitTowerSize
import Q484.Upper.BoxDimension
import Q484.MovingCompare.OrbitStream
import Q484.MovingCompare.OrbitWeakRank
import Q484.Compression.AssembleBox

namespace Q484.MovingCompare
open Q484.Upper Q484.Tensor Q484.Compression Q484.Quant Q484.Smooth Q484.Spectral Q484.Readout
open scoped Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {m s : ℕ}
    {X : Type} [Fintype X] [DecidableEq X]

theorem orbit_tower_box {Ξ σ D κ W : Type}
    [Fintype σ] [DecidableEq σ] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W]
    {j k M J d₀ N n₀ : ℕ} [NeZero N] {full : Finset σ}
    {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]
    (u : BoxInputs Ξ X D κ W k M J d₀ N full q) (hd₀ : 0 < d₀)
    (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K) (x : ℝ)
    (Z : Ξ → Matrix X X K) (digits : Fin (m*s) × Bool → ℤ → List Ξ)
    (encode : Fin (m*s) × Bool → ((Fin j → ℤ) ⊕ Finset (Fin j)) → Ξ)
    (ha : ∀ t z, ∀ a ∈ digits t z, ∃ l, boundedLetter M l ∧ encode t l = a)
    {R exponent precision z z₁ : ℝ}
    (hM : 4 ≤ M) (hf : full.card ≤ M)
    (hb : u.L₀ ≤ 2^(M^4)) (he : (2:ℝ)^(-(M:ℝ)^4)/3 ≤ u.ε)
    (ha₁ : u.a₁ ≤ 2^(M^4)) (hb₁ : u.b₁ ≤ 2^(M^4))
    (hx : 0 < Fintype.card X) (hX : Fintype.card X ≤ 2^(M^4))
    (hz : 0 ≤ z) (hz₁ : 0 ≤ z₁) (he₀ : 3*z+4 ≤ exponent) (he₁ : 3*z₁+4 ≤ exponent)
    (hp : 16*((M:ℝ)*R^exponent) ≤ precision)
    (r : ℕ)
    (hsplit : ∀ t l, boundedLetter M l → let a := encode t l
      ∃ L E : Matrix X X ℂ, (Z a).map (orbitEmbedding τ g) = u.U₀ a + L + E ∧
      L.rank ≤ r ∧ (∀ j y, ‖u.U₀ a j y‖ ≤ (2:ℝ)^((M:ℝ)*R^(2*(z+1)+1))) ∧ ∀ j y, ‖E j y‖ ≤ (2:ℝ)^(-3*precision) + (2:ℝ)^(-3*precision))
    (hblock : ∀ t l, boundedLetter M l → ∀ b j y, ‖u.M (encode t l) b j y‖ ≤ (2:ℝ)^((M:ℝ)*R^(3*z₁+1)))
    (hcost : ∀ t l, boundedLetter M l → u.cost (encode t l) ≤ ⌊(Fintype.card X:ℝ)/R^3⌋₊)
    (corr : Matrix X X K) {cap power : ℕ} {B₁ : ℝ} (hpower : 3 ≤ power)
    (hR : 4 ≤ R) (hpos : 0 ≤ B₁)
    (hr : (r:ℝ)*R^3 ≤ Fintype.card X)
    (hcorr : ((1-corr).rank:ℝ)*R^power ≤ Fintype.card X*B₁)
    {a stage rank : ℕ}
    (hlen : ∀ t z, (digits t z).length ≤ j*(3*2^j)) :
    let budget := (M:ℝ)*R^exponent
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
  intro budget
  have hd : (0:ℝ) ≤ 2*(2:ℝ)^(-2*precision) := by positivity
  obtain ⟨ht,_,hB,_,_,hsize,herr⟩ := orbit_tower_size (by omega : 1 ≤ M) hR hz he₀ hp hd
  obtain ⟨_,_,_,hC,hblockSize,_,_⟩ := orbit_tower_size (by omega : 1 ≤ M) hR hz₁ he₁ hp hd
  have hp₀ : 0 ≤ precision := le_trans (by positivity) hp
  have hp₁ : 1 ≤ precision := by
    have hm₁ : (1:ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
    have hbudget := one_le_mul_of_one_le_of_one_le hm₁
      (Real.one_le_rpow (by linarith : 1 ≤ R) (show 0 ≤ exponent by linarith))
    linarith only [hp,hbudget]
  have hl := (orbit_tower_precision hp₁ (by linarith : 3 ≤ R)).2.1
  have hd₀' : (0:ℝ) ≤ (2:ℝ)^(-3*precision) := by positivity
  have hsum := add_le_add hl hl
  exact orbit_sized_box u hd₀ τ g x Z digits encode ha hM hf hb he ha₁ hb₁ hx hX _ _ _ hB
    (add_nonneg hd₀' hd₀') r hsplit hblock hcost corr hpower (by linarith) hpos hr hcorr hp₀
    hC hblockSize ((add_le_add le_rfl hsum).trans hsize) (hsum.trans herr) hlen

end Q484.MovingCompare


