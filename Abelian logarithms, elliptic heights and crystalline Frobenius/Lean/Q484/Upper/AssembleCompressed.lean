import Q484.Tensor.OrbitCompressionBounded
import Q484.Upper.ModelNorm
import Q484.Tensor.OrbitCompression
import Q484.Upper.AssembleSigned
import Q484.Tensor.OrbitSelection
import Q484.Division.Disc
import Q484.Upper.Assemble
import Q484.Upper.NodeCard
import Q484.Upper.NodeSamples
import Q484.Upper.NodePlane
import Q484.Upper.NodeNumbers
import Q484.Upper.NodeLocal

namespace Q484.Upper
open Q484.Main Q484.Stopping Q484.Quant Q484.Spectral Q484.Readout Q484.Criterion
open Q484.Scales Q484.Smooth Real NumberField Finset
open scoped NumberField Classical

set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

open Q484.Tensor Q484.Compression
theorem assembleCompressed {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra F K] [IsScalarTower ℚ F K]
    [FiniteDimensional F K] [IsGalois F K] [Fintype (K ≃ₐ[F] K)]
    {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ) (pool : Finset ℕ)
    [∀ l : ↥pool, Fact l.val.Prime] {modulus aux : ℕ} [NeZero modulus]
    (haux : aux ∣ modulus) (hdv : ∀ l : ↥pool, l.val ∣ modulus)
    (eqns : Set (κ → ℤ))
    (comp : ∀ l : ↥pool, Submodule (ZMod l.val) (κ → ZMod l.val))
    (hc : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val eqns) (comp l))
    (act : (K ≃ₐ[F] K) →* CoordinateAut κ modulus) (r y : ℕ)
    (z : ∀ l : ↥pool, comp l →ₗ[ZMod l.val] reducedEquationLattice l.val eqns)
    (τ : K →ₐ[ℚ] ℂ) (i : F) (hi : τ (algebraMap F K i) = Complex.I)
    (fw : Q484.Local.complexBallApproximation K)
    (hr : 0 < r) (hy : 0 < y) (hpool : ∀ l ∈ pool, y ≤ l)
    {s d t L U m D N bits : ℕ} {a W C H : ℝ}
    {qExp pExp : ℝ} (nums : NodeNumbers U t m D a W qExp pExp)
    (hs : 0 < s) (hd : 0 < d) (hsU : (s : ℝ) ≤ U)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hdim : C + H ≤ (s : ℝ) + log d / log 2 + ((U : ℝ)^100)⁻¹)
    (hgap : 1 ≤ (s : ℝ) - 2 * H)
    (hL : L ≤ 2^N) (hK : Module.finrank ℚ K ≤ 2^N) (hN : (N : ℝ) ≤ (U : ℝ)^2)
    {Λ S X A I Y Ξ : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    (Z : Ξ → Matrix X X K) (digit : Λ → List Ξ)
    (terms : S → List (K × List Λ))
    (corr : S → Matrix X X K) (word : (Fin s → Fin 2) → List S)
    (out : Matrix (ChainEnd s d) X K) (input : Matrix X (ChainEnd s d) K)
    (U₀ E ε : (K ≃ₐ[F] K) → Ξ → Matrix X X ℂ)
    (M : (K ≃ₐ[F] K) → Ξ → A → Matrix Y Y ℂ)
    (bound : ℝ) (cost : (K ≃ₐ[F] K) → Ξ → ℕ)
    (B α B₀ δ R P C₀ T loss : ℝ)
    (hB : 1 ≤ B₀ + δ) (hd₀ : 0 ≤ δ) (hp : 0 ≤ P) (hc₀ : 0 ≤ C₀)
    (hB' : 1 ≤ B) (ha : 0 ≤ α)
    (hδ : ∀ l, (Fintype.card X : ℝ)^(digit l).length * ((digit l).length + 1 : ℕ) *
      B^(digit l).length * α ≤ δ)
    (hT : ∀ (σ : K →+* ℂ) a j k, ‖σ (corr a j k)‖ ≤ T)
    (hR : P * (B₀ + δ) + T ≤ R)
    (ho : ∀ (σ : K →+* ℂ) a b, ‖σ (out a b)‖ ≤ R)
    (hinput : ∀ (σ : K →+* ℂ) a b, ‖σ (input a b)‖ ≤ R)
    (hstation : ∀ (σ : K →+* ℂ) a, stationCost (Fintype.card X) (B₀ + δ)
      ((terms a).map fun c => (σ c.1, c.2)) ≤ P)
    (hw : ∀ w, (Fintype.card X : ℝ) * R *
      ((Fintype.card X : ℝ) ^ (word w).length * ((word w).length + 1 : ℕ) *
        R ^ (word w).length) * P ≤ C₀)
    (hcost : (Fintype.card (Entry s d) : ℝ) * C₀ ≤ (2 : ℝ) ^ loss)
    (hprec : δ * (2 : ℝ)^loss ≤ (2 : ℝ)^(-precision pExp m D))
    (G J₀ : Ideal (𝓞 K)) (hG : G ≠ ⊥)
    (hdeg : (Module.finrank ℚ K : ℝ) ≤ (2 : ℝ)^W)
    (hdisc : logb 2 |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) ≤ W)
    (hbits : (bits : ℝ) ≤ W) (hJ₀ : normalizedLogNorm J₀ ≤ W * log 2)
    (hnorm : normalizedLogNorm G = 2 * ((bits : ℝ) * log 2) +
      (s : ℝ) * (2 * ((bits : ℝ) * log 2) + normalizedLogNorm J₀)) :
    let letters := fun l => ((digit l).map Z).prod
    let base := fieldArray letters terms corr word out input
    let good := fun g : K ≃ₐ[F] K => FrequencyBudget
      ((samplingSubgroup e pool haux hdv (fun l => pulledGraph (hc l) (z l))).map
        (act g).toAddEquiv.toAddMonoidHom)
      ((integralSolutions eqns).toAddSubgroup.map (reduceIntegral modulus)) (y ^ r)
    (∃ j, base j ≠ 0) → (∀ j, IdealClears G (base j)) →
    (∀ v : K →ₐ[ℚ] ℂ, arrayNorm (fun j => v (base j)) + 1 ≤ (2 : ℝ)^W) →
    arrayNorm (fun j => τ (base j)) ≤ (2 : ℝ)^((U:ℝ)+1) →
    arrayNorm (identityEntry s d) ≤ (2 : ℝ)^((U:ℝ)+1) →
    arrayNorm ((fun j => τ (base j)) - identityEntry s d) ≤
      (2 : ℝ)^((U:ℝ) - (U:ℝ)^400) →
    (∀ (σ : K →+* ℂ) l j k, ‖σ (letters l j k)‖ ≤ B₀) →
    ( ∀ g, g ≠ 1 → good g → ∀ l, ∀ a ∈ digit l,
      (Z a).map (orbitEmbedding τ g) = U₀ g a + E g a + ε g a ∧
      ∀ j k, ‖U₀ g a j k‖ ≤ B ∧ ‖U₀ g a j k + ε g a j k‖ ≤ B ∧ ‖ε g a j k‖ ≤ α) →
    ( ∀ g, g ≠ 1 → good g →
      ∃ i : Matrix ((Y × A) × I) X ℂ, ∃ p : Matrix X ((Y × A) × I) ℂ, p * i = 1 ∧
        (∀ a b, ‖i a b‖ ≤ bound) ∧ (∀ a b, ‖p a b‖ ≤ bound) ∧
      ∀ w : List Ξ, (i * (w.map (U₀ g)).prod * p -
        repeatedBlock I (Matrix.blockDiagonal (fun a => (w.map fun l => M g l a).prod))).rank ≤
        (if w.isEmpty then Fintype.card ((Y × A) × I) - Fintype.card X else 0) +
          (w.map (cost g)).sum) →
    ∃ V : (K ≃ₐ[F] K) → Λ → Matrix X X ℂ,
      (∀ g, g ≠ 1 → good g →
        (∀ l j k, ‖V g l j k‖ ≤ B₀ + δ) ∧
        arrayNorm (orbitSelectionModel τ terms corr word out input V g) + 1 ≤ (2:ℝ)^W + 1 ∧
        ∃ i : Matrix ((Y × A) × I) X ℂ, ∃ p : Matrix X ((Y × A) × I) ℂ, p * i = 1 ∧
        (∀ a b, ‖i a b‖ ≤ bound) ∧ (∀ a b, ‖p a b‖ ≤ bound) ∧
        ∀ l, (i * V g l * p - repeatedBlock I (Matrix.blockDiagonal
          (fun a => ((digit l).map fun j => M g j a).prod))).rank ≤
          ((digit l).map fun j => (E g j).rank).sum +
            ((if (digit l).isEmpty then Fintype.card ((Y × A) × I) - Fintype.card X else 0) +
              ((digit l).map (cost g)).sum)) ∧
      let model := orbitSelectionModel τ terms corr word out input V
      let f := orbitEmbedding (F := F) τ
      let bad := univ.filter (fun g : K ≃ₐ[F] K => complementEvent
        (fun l : ↥pool => reducedEquationLattice l.val eqns) comp hc
        (fun l => reduceRepresentation (hdv l) act) r g z)
      ∀ (plane : NodePlane (Option (↥bad × Bool)) s d t L U C H),
        (∀ ω, plane.φ ω 0 = 0) →
        (∀ ξ ∈ shiftIdeal (upperQ qExp m D) (powerArray base t),
          (∀ g ∈ bad, ‖f g ξ‖ ≤ (2 : ℝ) ^ (precision pExp m D / 3)) →
          ∃ p : (↥bad × Bool) → ChainEntries s d t → Polynomial GaussianInt,
            (∀ j, (∑ v, p v j).natDegree ≤ 2*L) ∧
            (∀ v ω, Nonempty (AssignedData (plane.φ ω) plane.a
              (edgeExpense s (stationAbscissa s U) U C H) (p v))) ∧
            Nonempty (RoundedFactors (signedArrays model bad) (signedWeights f bad ξ)
              t (fun j => ∑ v, p v j) L (nodeBits U (upperQ qExp m D))
              (precision pExp m D / 3) ((2 : ℝ)^(-((U:ℝ)^380))))) →
      Nonempty (NodeOrbitData e pool haux hdv eqns comp hc act r y z ((D : ℝ)^(-a))) := by
  intro letters base good hbase clears hB₁ hτ hI hε hb split grid
  obtain ⟨V,_,cert⟩ := orbitCompressionBounded (I:=I) τ good Z digit terms corr word out input
    U₀ E ε M cost B α B₀ δ R P C₀ T loss (precision pExp m D) hB hd₀ hp hc₀ hB' ha hδ
    split bound grid hb hT hR ho hinput hstation hw hcost hprec
  refine ⟨V,fun g hg h => ⟨(cert g hg h).1,
    (cert g hg h).2.1.some.modelNorm nums.hP (hB₁ (orbitEmbedding τ g)),(cert g hg h).2.2⟩,?_⟩
  intro model
  exact assembleSigned e pool haux hdv eqns comp hc act r y z τ i hi
    (Q484.Division.centeredDiscCover_of_fw fw) hr hy hpool nums hs hd hsU hC hH hdim hgap
    hL hK hN base hbase G J₀ hG clears hdeg hdisc hbits hJ₀ hnorm hB₁ hτ hI hε
    model (fun g hg h => (cert g hg h).2.1)

end Q484.Upper


