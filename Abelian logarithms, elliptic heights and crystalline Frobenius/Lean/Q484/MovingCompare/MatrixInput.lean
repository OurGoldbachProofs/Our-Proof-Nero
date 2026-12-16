import Q484.MovingCompare.RoundUnsigned
import Q484.MovingCompare.ChainLocal
import Q484.MovingCompare.CostField
import Q484.MovingCompare.Family

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Q484.Quant Q484.Readout Q484.Smooth Q484.Scales
open Real NumberField Polynomial Filter
open scoped NumberField Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra F K] [IsScalarTower ℚ F K]
    [FiniteDimensional F K] [IsGalois F K] [Fintype (K ≃ₐ[F] K)]

structure MatrixInput (event : (K ≃ₐ[F] K) → Prop) (u m degree : ℕ) (W precision : ℝ) where
  s : ℕ
  d : ℕ
  t : ℕ
  A : ℕ
  ρ : ℕ
  I : Type
  H : Type
  S : Type
  [finI : Fintype I]
  [finH : Fintype H]
  [decI : DecidableEq I]
  [decH : DecidableEq H]
  τ : K →ₐ[ℚ] ℂ
  ii : F
  hii : τ (algebraMap F K ii) = Complex.I
  base : Entry s d → K
  grid : GridInput τ base u W
  model : (K ≃ₐ[F] K) → Entry s d → ℂ
  chain : ∀ g : K ≃ₐ[F] K, g ≠ 1 → event g → Nonempty (LocalInput τ g base (model g) precision)
  htime : (t : ℝ) = (u : ℝ)^100
  cover : DiscCover K
  label : ↥(badSet event) → (Fin s → Fin 2) → ℕ → S
  c : S → Fin A → Matrix H H ℂ
  P : S → Matrix (RoundState A I H) (Fin ρ) ℂ
  Q : S → Matrix (Fin ρ) (RoundState A I H) ℂ
  X : ↥(badSet event) → Matrix (EndIndex s d) (RoundState A I H) ℂ
  Y : ↥(badSet event) → Matrix (RoundState A I H) (EndIndex s d) ℂ
  a : ℕ
  k : ℕ
  b : ℕ
  bits : ℕ
  M : ℝ
  R : ℝ
  prec : ℝ
  D : ℝ
  amp : ℝ
  r : ℝ
  δ : ℝ
  C : ℝ
  err : ℝ
  hak : k+1 ≤ a
  hk : (2 : ℝ)^(precision / 3) ≤ 2^k
  hm : 0 ≤ M
  hp : 0 ≤ prec
  ht : ∀ g ∈ (badSet event), arrayNorm (model g) + 1 ≤ R
  hb : (Fintype.card (↥(badSet event) × Bool) : ℝ) ≤ (2 : ℝ) ^ D
  hh : (t : ℝ) * R ^ (t - 1) ≤ (2 : ℝ) ^ amp
  hc : ∀ z i u v, ‖c z i u v‖ ≤ 2^k
  hP : ∀ z u i, ‖P z u i‖ ≤ 2^k
  hQ : ∀ z i v, ‖Q z i v‖ ≤ 2^k
  hX : ∀ i j u, ‖X i j u‖ ≤ 2^k
  hY : ∀ i u j, ‖Y i u j‖ ≤ 2^k
  hF : ∀ z u v, ‖(assignedBlocks (repeatedInput I (c z)) + P z * Q z) u v‖ ≤ 2^k
  hT : ∀ i : ↥(badSet event), model i.val =
      roundChain (fun w j => assignedBlocks (repeatedInput I (c (label i w j))) +
        P (label i w j) * Q (label i w j)) (X i) (Y i)
  hr : 0 ≤ r
  hwidth : (Fintype.card (RoundState A I H) : ℝ) * r ≤ (2 : ℝ) ^ (-(bits : ℝ))
  hunit : r ≤ (2 : ℝ) ^ (-(bits : ℝ))
  hM : (Fintype.card (RoundState A I H) : ℝ) * (2^k+r) ≤ M
  hM' : 2^k+r ≤ M
  hd : 0 ≤ δ
  budget : ((s : ℝ) + 2) * M ^ (s + 1) * (2 : ℝ) ^ (-(bits : ℝ)) ≤ δ
  hδ : Real.sqrt (Fintype.card (Entry s d)) * δ ≤ (2 : ℝ) ^ (-prec)
  hC : 0 ≤ C
  he : let ε := (1 : ℝ)/2^a; ε + ρ * (ε * 2^k + (2^k + ε) * ε) ≤ r
  hcost : let W := 2*((a+k+1 : ℕ) : ℝ); W+W + ρ * (W*W) ≤ C
  loss : (2 : ℝ) ^ (-prec + D + (precision / 3) + amp) + (Fintype.card (↥(badSet event) × Bool) : ℝ) * (1/2^a) * R ^ t +
      Real.sqrt ((Fintype.card (ChainEntries s d t) : ℝ) *
        ((Fintype.card (↥(badSet event) × Bool) : ℝ) * ((2*((a+k+1 : ℕ) : ℝ)) *
          (((Fintype.card (RoundState A I H) : ℝ) * C) ^ (s + 2)) ^ t)) ^ 2 /
        (2 ^ (b+1)) ^ 2) ≤ err
  bit : ∀ i (j : Fin s) (w w' : Fin s → Fin 2), w j = w' j →
      label i w j.val = label i w' j.val
  sys : PlaneSystem (↥(badSet event) × Bool) I H s d t (a+t*(a+s*(a+a)+a)) A ρ u
  hbpos : 0 < (b : ℝ)
  hbw : (b : ℝ) ≤ W
  herr : err ≤ (2 : ℝ)^(-((u : ℝ)^380))
  hK : Module.finrank ℚ K ≤ m^degree
  hdisc : |(NumberField.discr K : ℝ)| ≤ ((m : ℝ)^degree)^(Module.finrank ℚ K)
  hL : a+t*(a+s*(a+a)+a) ≤ 2^(u^2)

theorem MatrixInput.realize {event : (K ≃ₐ[F] K) → Prop} {u m degree : ℕ} {W precision : ℝ}
    (v : MatrixInput event u m degree W precision)
    (hf : Module.finrank ℚ K ≤ m^degree →
      |(NumberField.discr K : ℝ)| ≤ ((m : ℝ)^degree)^(Module.finrank ℚ K) →
      (u : ℝ) ≤ (u : ℝ)^2 ∧ Module.finrank ℚ K ≤ 2^u ∧
      logb 2 (Module.finrank ℚ K : ℝ) ≤ W ∧
      logb 2 |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) ≤ W ∧
      (0 : ℕ) ≤ 2^u) : Nonempty (Realization event u W precision) := by
  letI := v.finI
  letI := v.finH
  letI := v.decI
  letI := v.decH
  obtain ⟨_,hK,hfield,hdisc,_⟩ := hf v.hK v.hdisc
  have hN : ((u^2 : ℕ) : ℝ) ≤ (u : ℝ)^2 := by simp
  have hK' : Module.finrank ℚ K ≤ 2^(u^2) :=
    hK.trans (Nat.pow_le_pow_right (by decide) (show u ≤ u^2 by nlinarith))
  exact fromUnsigned
    v.τ v.ii v.hii v.base v.grid v.model (fun g hg he => (Classical.choice (v.chain g hg he)).data) v.htime
    (u^2) hN hK' hfield hdisc v.cover v.label v.c
    v.P v.Q v.X v.Y v.a v.k v.b v.bits
    v.M v.R v.prec v.D v.amp v.r v.δ v.C
    v.err v.hk v.hak v.hm v.hp v.ht v.hb v.hh
    v.hc v.hP v.hQ v.hX v.hY v.hF v.hT v.hr
    v.hwidth v.hunit v.hM v.hM' v.hd v.budget v.hδ v.hC
    v.he v.hcost v.loss v.bit v.sys v.hL v.hbpos v.hbw
    v.herr

end
end Q484.MovingCompare




