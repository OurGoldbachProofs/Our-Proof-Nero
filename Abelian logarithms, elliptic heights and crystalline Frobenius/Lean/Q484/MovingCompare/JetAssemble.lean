import Q484.MovingCompare.JetInput
import Q484.MovingCompare.VarRealized

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Q484.Quant Q484.Readout Q484.Smooth
open Real NumberField Polynomial
open scoped NumberField Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] [FiniteDimensional F K] [IsGalois F K]
    [Fintype (K ≃ₐ[F] K)]

theorem JetInput.realize {event : (K ≃ₐ[F] K) → Prop} {u m degree : ℕ} {W precision : ℝ}
    (v : JetInput event u m degree W precision) (hu : 106 ≤ u)
    (hK : Module.finrank ℚ K ≤ 2^u)
    (hfield : logb 2 (Module.finrank ℚ K : ℝ) ≤ W)
    (hdisc : logb 2 |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) ≤ W) :
    Nonempty (Realization event u W precision) := by
  let J := ↥(badSet event) × Bool
  let z := fun i : J => v.z i.1
  choose c P Q X Y h using fun i : J =>
    oneJetSigns (z i).jet (z i).hB (z i).hD (z i).hE (z i).hF (z i).hQ (z i).bit i.2
  have hT (i : J) : signedArrays v.model (badSet event) i =
      roundChain (fun w j => assignedBlocks (repeatedInput (z i).I (c i ((z i).label w j))) +
        P i ((z i).label w j) * Q i ((z i).label w j)) (X i) (Y i) := by
    refine Eq.trans ?_ (h i).2.2.2.2.2.2
    rcases i with ⟨i,b⟩
    cases b <;> rfl
  have hm : 0 ≤ (2:ℝ)^v.k + v.r := add_nonneg (by positivity) v.hr
  obtain ⟨c',P',Q',B,Y',q,dq,dU,dB,dY,_,hrnd⟩ :=
    varRealized (t := v.t) (orbitEmbedding (F := F) v.τ) (badSet event)
      (fun i => (z i).A) (fun i => (z i).ρ) (fun i => (z i).I) (fun i => (z i).H)
      (fun i => (z i).S) v.model (fun i => (z i).label) c P Q X Y v.a v.k v.b v.bits
      v.M v.R v.prec v.D (precision / 3) v.amp v.r v.δ v.C v.err v.N
      (fun i => v.hN i.1) v.hk v.hak v.hm v.hp v.ht v.hb v.hh
      (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2.1)
      (fun i => (h i).2.2.2.1) (fun i => (h i).2.2.2.2.1) (fun i => (h i).2.2.2.2.2.1)
      hT v.hr (fun i => (mul_le_mul_of_nonneg_right (v.hN i.1) v.hr).trans v.hwidth) v.hunit
      (fun i => (mul_le_mul_of_nonneg_right (v.hN i.1) hm).trans v.hM)
      v.hM' v.hd v.budget v.hδ v.hC (fun i => v.he i.1) (fun i => v.hcost i.1) v.loss
  have hN : ((u^2 : ℕ) : ℝ) ≤ (u : ℝ)^2 := by simp
  have hK' : Module.finrank ℚ K ≤ 2^(u^2) :=
    hK.trans (Nat.pow_le_pow_right (by decide) (show u ≤ u^2 by nlinarith))
  have hu' : (8:ℝ) ≤ u := by exact_mod_cast (show 8 ≤ u by omega)
  exact ⟨⟨v.τ,v.ii,v.hii,v.s,v.d,v.base,v.grid,v.model,v.chain,v.t,v.htime,u^2,hN,hK',
    hfield,hdisc,v.cover,_,network_degree hu v.hsU v.htime v.ha,q,
    varWave (A := fun i : J => (z i).A) (I := fun i : J => (z i).I) (H := fun i : J => (z i).H)
      (S := fun i : J => (z i).S) v.t v.a (fun i => (z i).label)
      (fun i a => assignedPolynomial (c' i a) (P' i a) (Q' i a)) B Y' q dq dU dB dY,
    varPlane (A := fun i : J => (z i).A) (ρ := fun i : J => (z i).ρ)
      (I := fun i : J => (z i).I) (H := fun i : J => (z i).H) (S := fun i : J => (z i).S)
      v.t v.a v.plane v.hs hu' v.hsU v.hmain v.hdata v.hdim v.hgap
      (fun i => v.assigned i.1) (fun i => (z i).label) (fun i => (z i).bit)
      c' P' Q' B Y' q dq dU dB dY,
    v.b,v.hbpos,v.hbw,v.err,v.herr,hrnd⟩⟩

end
end Q484.MovingCompare
