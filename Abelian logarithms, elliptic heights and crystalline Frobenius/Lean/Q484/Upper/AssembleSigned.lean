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

theorem assembleSigned {K F : Type} [Field K] [NumberField K]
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
    (cover : CenteredDiscCover K)
    (hr : 0 < r) (hy : 0 < y) (hpool : ∀ l ∈ pool, y ≤ l)
    {s d t L U m D N bits : ℕ} {a W C H : ℝ}
    {qExp pExp : ℝ} (nums : NodeNumbers U t m D a W qExp pExp)
    (hs : 0 < s) (hd : 0 < d) (hsU : (s : ℝ) ≤ U)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hdim : C + H ≤ (s : ℝ) + log d / log 2 + ((U : ℝ)^100)⁻¹)
    (hgap : 1 ≤ (s : ℝ) - 2 * H)
    (hL : L ≤ 2^N) (hK : Module.finrank ℚ K ≤ 2^N) (hN : (N : ℝ) ≤ (U : ℝ)^2)
    (base : Entry s d → K) (hbase : ∃ j, base j ≠ 0)
    (G J₀ : Ideal (𝓞 K)) (hG : G ≠ ⊥) (clears : ∀ j, IdealClears G (base j))
    (hdeg : (Module.finrank ℚ K : ℝ) ≤ (2 : ℝ)^W)
    (hdisc : logb 2 |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) ≤ W)
    (hbits : (bits : ℝ) ≤ W) (hJ₀ : normalizedLogNorm J₀ ≤ W * log 2)
    (hnorm : normalizedLogNorm G = 2 * ((bits : ℝ) * log 2) +
      (s : ℝ) * (2 * ((bits : ℝ) * log 2) + normalizedLogNorm J₀))
    (hB : ∀ v : K →ₐ[ℚ] ℂ, arrayNorm (fun j => v (base j)) + 1 ≤ (2 : ℝ)^W)
    (hτ : arrayNorm (fun j => τ (base j)) ≤ (2 : ℝ)^((U:ℝ)+1))
    (hI : arrayNorm (identityEntry s d) ≤ (2 : ℝ)^((U:ℝ)+1))
    (hε : arrayNorm ((fun j => τ (base j)) - identityEntry s d) ≤
      (2 : ℝ)^((U:ℝ) - (U:ℝ)^400))
    (model : (K ≃ₐ[F] K) → Entry s d → ℂ)
    (chain : ∀ g : K ≃ₐ[F] K, g ≠ 1 → FrequencyBudget
      ((samplingSubgroup e pool haux hdv (fun l => pulledGraph (hc l) (z l))).map
        (act g).toAddEquiv.toAddMonoidHom)
      ((integralSolutions eqns).toAddSubgroup.map (reduceIntegral modulus)) (y ^ r) →
        Nonempty (ChainData τ g base (model g) (precision pExp m D))) :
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
  intro f bad plane zeroφ rounding
  have he : 1 ∉ bad := (nodeSamples τ i hi e pool haux hdv eqns comp hc act r y z hr hy hpool).2.1
  let good := fun ξ : K => ξ ∈ shiftIdeal (upperQ qExp m D) (powerArray base t) ∧
    ∀ g ∈ bad, ‖f g ξ‖ ≤ (2 : ℝ) ^ (precision pExp m D / 3)
  let p := fun ξ : K => if h : good ξ then (rounding ξ h.1 h.2).choose else 0
  have hp (ξ : K) (j : ChainEntries s d t) : (∑ v, p ξ v j).natDegree ≤ 2*L := by
    by_cases h : good ξ
    · simp only [p,dif_pos h]
      exact (rounding ξ h.1 h.2).choose_spec.1 j
    · simp [p,h]
  refine ⟨assembleNode e pool haux hdv eqns comp hc act r y z τ i hi cover nums plane
    hs hd hsU hC hH hdim hgap hL (nodeCard τ i hi bad he hK) hN
    (nodePoly p) (nodePoly_degree p hp) ?_ base hbase G J₀ hG clears hdeg hdisc hbits hJ₀
    hnorm hB hτ hI hε model chain ?_⟩
  · intro ξ v ω
    cases v with
    | none => exact Or.inr ⟨rfl,zeroφ ω⟩
    | some v =>
      by_cases h : good ξ
      · left
        simp only [nodePoly_some,p,dif_pos h]
        exact (rounding ξ h.1 h.2).choose_spec.2.1 v ω
      · exact Or.inr ⟨by simp [p,h],zeroφ ω⟩
  · intro f' bad' ξ hξ hg
    have h : good ξ := ⟨hξ,hg⟩
    rw [nodePoly_sum_fun]
    simp only [p,dif_pos h]
    exact (rounding ξ h.1 h.2).choose_spec.2.2

end Q484.Upper
