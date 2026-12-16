import Q484.Upper.NodePlane
import Q484.Upper.NodeNumbers
import Q484.Upper.NodeLocal

namespace Q484.Upper
open Q484.Main Q484.Stopping Q484.Quant Q484.Spectral Q484.Readout Q484.Criterion
open Q484.Scales Q484.Smooth Real NumberField Finset
open scoped NumberField Classical

set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

noncomputable def assembleNode {K F : Type} [Field K] [NumberField K]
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
    {J : Type} [Fintype J] [Nonempty J]
    {s d t L U m D N bits : ℕ} {a W C H : ℝ}
    {qExp pExp : ℝ} (nums : NodeNumbers U t m D a W qExp pExp)
    (plane : NodePlane J s d t L U C H)
    (hs : 0 < s) (hd : 0 < d) (hsU : (s : ℝ) ≤ U)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hdim : C + H ≤ (s : ℝ) + log d / log 2 + ((U : ℝ)^100)⁻¹)
    (hgap : 1 ≤ (s : ℝ) - 2 * H)
    (hL : L ≤ 2^N) (hJ : Fintype.card J ≤ 2^N) (hN : (N : ℝ) ≤ (U : ℝ)^2)
    (p : K → J → ChainEntries s d t → Polynomial GaussianInt)
    (hp : ∀ ξ j, (∑ v, p ξ v j).natDegree ≤ 2*L)
    (assigned : ∀ ξ v ω, Nonempty (AssignedData (plane.φ ω) plane.a
      (edgeExpense s (stationAbscissa s U) U C H) (p ξ v)) ∨ (p ξ v = 0 ∧ plane.φ ω 0 = 0))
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
        Nonempty (ChainData τ g base (model g) (precision pExp m D)))
    (rounding :
      let f := orbitEmbedding (F := F) τ
      let bad := univ.filter (fun g : K ≃ₐ[F] K => complementEvent
        (fun l : ↥pool => reducedEquationLattice l.val eqns) comp hc
        (fun l => reduceRepresentation (hdv l) act) r g z)
      ∀ ξ ∈ shiftIdeal (upperQ qExp m D) (powerArray base t),
        (∀ g ∈ bad, ‖f g ξ‖ ≤ (2 : ℝ) ^ (precision pExp m D / 3)) →
        Nonempty (RoundedFactors (signedArrays model bad) (signedWeights f bad ξ)
          t (fun j => ∑ v, p ξ v j) L (nodeBits U (upperQ qExp m D))
          (precision pExp m D / 3) ((2 : ℝ)^(-((U:ℝ)^380))))) :
    NodeOrbitData e pool haux hdv eqns comp hc act r y z ((D : ℝ)^(-a)) := by
  obtain ⟨h0,hend,hx,_,hmono⟩ := stationAbscissa_bounds hs nums.hu hsU
  have hf : logb 2 (Module.finrank ℚ K : ℝ) ≤ W := by
    have hpos : 0 < (Module.finrank ℚ K : ℝ) := by
      exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
    exact (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hpos).mpr hdeg
  refine @NodeOrbitData.mk K F _ _ _ _ _ _ _ _ _ κ _ _ e pool _ modulus aux _ haux hdv
    eqns comp hc act r y z _ plane.Ω J _ _ _ τ i hi L s d t hd plane.diam plane.a U _
    plane.ha plane.φ plane.ψ plane.unitφ plane.mono plane.restrict plane.unit plane.add
    plane.atg p _ _ nums.hb nums.hq (nodeRing K) (nodeRing_frac K) _ _ nums.hD nums.hbig
    nums.htol nums.hsmall nums.hu nums.ht rfl N hL hJ plane.haU hN hp _ C H _ hsU h0 hend hx
    hmono hdim hgap (edgeExpense_nonneg hC hH hend hmono) assigned plane.scalar cover base
    hbase (nodeRing_mem K) model _ ((2:ℝ)^((U:ℝ)-(U:ℝ)^400)) ((2:ℝ)^W) ((2:ℝ)^((U:ℝ)+1)) ((2:ℝ)^(-((U:ℝ)^380))) nums.hP (by positivity) ?_
  exact ⟨⟨G,hG,clears,nums.hnorm s bits _ _ _ _ hf hdisc hsU hbits hJ₀ hnorm⟩,
    chain,hB,hτ,hI,hε,rounding,nums.herror _ _ _ _ _ (by positivity) (by positivity)
      (by positivity) (by positivity) hdeg le_rfl le_rfl le_rfl le_rfl,
    ⟨rfl,plane.ideal⟩,plane.size.1,nums.hfinal _ plane.size.2⟩

end Q484.Upper

