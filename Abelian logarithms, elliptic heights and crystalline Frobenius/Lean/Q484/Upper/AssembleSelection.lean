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
theorem assembleSelection {K F : Type} [Field K] [NumberField K]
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
    {Λ S X A I Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    (letters : Λ → Matrix X X K) (terms : S → List (K × List Λ))
    (corr : S → Matrix X X K) (word : (Fin s → Fin 2) → List S)
    (out : Matrix (ChainEnd s d) X K) (input : Matrix X (ChainEnd s d) K)
    (ideal : (K ≃ₐ[F] K) → Λ → Matrix X X ℂ) (ρ : (K ≃ₐ[F] K) → Λ → ℕ)
    (B₀ δ R P C₀ T loss : ℝ)
    (hB₀ : 1 ≤ B₀ + δ) (hδ : 0 ≤ δ) (hP : 0 ≤ P) (hC₀ : 0 ≤ C₀)
    (hb : ∀ (σ : K →+* ℂ) l j k, ‖σ (letters l j k)‖ ≤ B₀)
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
    (incl : (K ≃ₐ[F] K) → Matrix ((Y × A) × I) X ℂ)
    (proj : (K ≃ₐ[F] K) → Matrix X ((Y × A) × I) ℂ)
    (M : (K ≃ₐ[F] K) → Λ → A → Matrix Y Y ℂ)
    (G J₀ : Ideal (𝓞 K)) (hG : G ≠ ⊥)
    (hdeg : (Module.finrank ℚ K : ℝ) ≤ (2 : ℝ)^W)
    (hdisc : logb 2 |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) ≤ W)
    (hbits : (bits : ℝ) ≤ W) (hJ₀ : normalizedLogNorm J₀ ≤ W * log 2)
    (hnorm : normalizedLogNorm G = 2 * ((bits : ℝ) * log 2) +
      (s : ℝ) * (2 * ((bits : ℝ) * log 2) + normalizedLogNorm J₀)) :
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
    (∀ g, g ≠ 1 → good g → proj g * incl g = 1) →
    (∀ g, g ≠ 1 → good g → ∀ l, ∃ V : Matrix X X ℂ,
      (ideal g l - V).rank ≤ ρ g l ∧
      ∀ j k, ‖V j k - orbitEmbedding τ g (letters l j k)‖ ≤ δ) →
    ∃ V : (K ≃ₐ[F] K) → Λ → Matrix X X ℂ,
      (∀ g, g ≠ 1 → good g → ∀ l, (ideal g l - V g l).rank ≤ ρ g l) ∧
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
  intro base good hbase clears hB hτ hI hε hip sel
  obtain ⟨V,_,hrank,chain⟩ := orbitSelectionChain (H:=Y) (A:=A) (I:=I)
    τ good letters terms corr word out input ideal ρ B₀ δ R P C₀ T loss (precision pExp m D)
    hB₀ hδ hP hC₀ sel hb hT hR ho hinput hstation hw hcost hprec
  refine ⟨V,hrank,?_⟩
  intro model
  exact assembleSigned e pool haux hdv eqns comp hc act r y z τ i hi
    (Q484.Division.centeredDiscCover_of_fw fw) hr hy hpool nums hs hd hsU hC hH hdim hgap
    hL hK hN base hbase G J₀ hG clears hdeg hdisc hbits hJ₀ hnorm hB hτ hI hε
    model (chain incl proj hip M)

end Q484.Upper

