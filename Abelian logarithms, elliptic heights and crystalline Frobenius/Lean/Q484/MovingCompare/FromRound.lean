import Q484.MovingCompare.Realization
import Q484.MovingCompare.PlaneSystem
import Q484.MovingCompare.RoundRealized

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Q484.Quant Q484.Readout Q484.Smooth
open Real NumberField Polynomial
open scoped NumberField Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {s d t A ρ : ℕ} {I H K F S : Type} [Fintype I] [Fintype H]
    [DecidableEq I] [DecidableEq H] [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra F K] [IsScalarTower ℚ F K]
    [FiniteDimensional F K] [IsGalois F K] [Fintype (K ≃ₐ[F] K)]

theorem fromRound {event : (K ≃ₐ[F] K) → Prop} {u : ℕ} {W precision : ℝ}
    (τ : K →ₐ[ℚ] ℂ) (ii : F) (hii : τ (algebraMap F K ii) = Complex.I)
    (base : Entry s d → K) (grid : GridInput τ base u W)
    (model : (K ≃ₐ[F] K) → Entry s d → ℂ)
    (chain : ∀ g : K ≃ₐ[F] K, g ≠ 1 → event g → Nonempty (ChainData τ g base (model g) precision))
    (htime : (t : ℝ) = (u : ℝ)^100)
    (N : ℕ) (hN : (N : ℝ) ≤ (u : ℝ)^2) (hK : Module.finrank ℚ K ≤ 2^N)
    (hfield : logb 2 (Module.finrank ℚ K : ℝ) ≤ W)
    (hdisc : logb 2 |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) ≤ W)
    (cover : DiscCover K)
    (label : ↥(badSet event) × Bool → (Fin s → Fin 2) → ℕ → S)
    (c : S → Fin A → Matrix H H ℂ)
    (P : S → Matrix (RoundState A I H) (Fin ρ) ℂ)
    (Q : S → Matrix (Fin ρ) (RoundState A I H) ℂ)
    (X : ↥(badSet event) × Bool → Matrix (EndIndex s d) (RoundState A I H) ℂ)
    (Y : ↥(badSet event) × Bool → Matrix (RoundState A I H) (EndIndex s d) ℂ)
    (a k b bits : ℕ) (M R prec D amp r δ C err : ℝ)
    (hk : (2 : ℝ)^(precision / 3) ≤ 2^k) (hak : k+1 ≤ a)
    (hm : 0 ≤ M) (hp : 0 ≤ prec) (ht : ∀ g ∈ (badSet event), arrayNorm (model g) + 1 ≤ R)
    (hb : (Fintype.card (↥(badSet event) × Bool) : ℝ) ≤ (2 : ℝ) ^ D)
    (hh : (t : ℝ) * R ^ (t - 1) ≤ (2 : ℝ) ^ amp)
    (hc : ∀ z i u v, ‖c z i u v‖ ≤ 2^k)
    (hP : ∀ z u i, ‖P z u i‖ ≤ 2^k) (hQ : ∀ z i v, ‖Q z i v‖ ≤ 2^k)
    (hX : ∀ i j u, ‖X i j u‖ ≤ 2^k) (hY : ∀ i u j, ‖Y i u j‖ ≤ 2^k)
    (hF : ∀ z u v, ‖(assignedBlocks (repeatedInput I (c z)) + P z * Q z) u v‖ ≤ 2^k)
    (hT : ∀ i, signedArrays model (badSet event) i =
      roundChain (fun w j => assignedBlocks (repeatedInput I (c (label i w j))) +
        P (label i w j) * Q (label i w j)) (X i) (Y i))
    (hr : 0 ≤ r)
    (hwidth : (Fintype.card (RoundState A I H) : ℝ) * r ≤ (2 : ℝ) ^ (-(bits : ℝ)))
    (hunit : r ≤ (2 : ℝ) ^ (-(bits : ℝ)))
    (hM : (Fintype.card (RoundState A I H) : ℝ) * (2^k+r) ≤ M)
    (hM' : 2^k+r ≤ M)
    (hd : 0 ≤ δ)
    (budget : ((s : ℝ) + 2) * M ^ (s + 1) * (2 : ℝ) ^ (-(bits : ℝ)) ≤ δ)
    (hδ : Real.sqrt (Fintype.card (Entry s d)) * δ ≤ (2 : ℝ) ^ (-prec))
    (hC : 0 ≤ C)
    (he : let ε := (1 : ℝ)/2^a
          ε + ρ * (ε * 2^k + (2^k + ε) * ε) ≤ r)
    (hcost : let W := 2*((a+k+1 : ℕ) : ℝ)
             W+W + ρ * (W*W) ≤ C)
    (loss : (2 : ℝ) ^ (-prec + D + (precision / 3) + amp) + (Fintype.card (↥(badSet event) × Bool) : ℝ) * (1/2^a) * R ^ t +
      Real.sqrt ((Fintype.card (ChainEntries s d t) : ℝ) *
        ((Fintype.card (↥(badSet event) × Bool) : ℝ) * ((2*((a+k+1 : ℕ) : ℝ)) *
          (((Fintype.card (RoundState A I H) : ℝ) * C) ^ (s + 2)) ^ t)) ^ 2 /
        (2 ^ (b+1)) ^ 2) ≤ err) 
    (bit : ∀ i (j : Fin s) (w w' : Fin s → Fin 2), w j = w' j →
      label i w j.val = label i w' j.val)
    (sys : PlaneSystem (↥(badSet event) × Bool) I H s d t (a+t*(a+s*(a+a)+a)) A ρ u)
    (hL : a+t*(a+s*(a+a)+a) ≤ 2^N) (hbpos : 0 < (b : ℝ)) (hbw : (b : ℝ) ≤ W)
    (herr : err ≤ (2 : ℝ)^(-((u : ℝ)^380))) :
    Nonempty (Realization event u W precision) := by
  obtain ⟨c',P',Q',B,Y',q,dq,dU,dB,dY,_,hrnd⟩ :=
    roundRealized (orbitEmbedding (F := F) τ) (badSet event) model label c P Q X Y
      a k b bits M R prec D (precision / 3) amp r δ C err hk hak hm hp ht hb hh hc hP hQ
      hX hY hF hT hr hwidth hunit hM hM' hd budget hδ hC he hcost loss
  exact ⟨⟨τ,ii,hii,s,d,base,grid,model,chain,t,htime,N,hN,hK,hfield,hdisc,cover,_,hL,q,
    roundWave t a label (fun z => assignedPolynomial (c' z) (P' z) (Q' z)) B Y' q dq dU dB dY,
    sys.realize a label bit c' P' Q' B Y' q dq dU dB dY,b,hbpos,hbw,err,herr,fun ξ h => (hrnd ξ h).map VarFactors.ofFixed⟩⟩

end
end Q484.MovingCompare

