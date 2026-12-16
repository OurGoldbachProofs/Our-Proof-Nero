import Q484.MovingCompare.JetSigns
import Q484.MovingCompare.VarPlane
import Q484.MovingCompare.NetworkDegree
import Q484.MovingCompare.Realization

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Q484.Quant Q484.Readout Q484.Smooth
open Real NumberField Polynomial
open scoped NumberField Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

structure JetPiece {s d : ℕ} (model : Entry s d → ℂ) (k : ℕ) where
  A : ℕ
  ρ : ℕ
  I : Type
  H : Type
  S : Type
  [fi : Fintype I]
  [fh : Fintype H]
  [di : DecidableEq I]
  [dh : DecidableEq H]
  label : (Fin s → Fin 2) → ℕ → S
  bit : ∀ (j : Fin s) (w w' : Fin s → Fin 2), w j = w' j →
      label w j.val = label w' j.val
  B : ℝ
  D : ℝ
  C : ℝ
  E : ℝ
  jet : JetRound model label A ρ I H B D C E
  hB : B ≤ 2^k
  hD : D ≤ 2^k
  hE : E ≤ 2^k
  hF : E + C ≤ 2^k
  hQ : (Fintype.card (RoundState A I H) : ℝ) * C ≤ 2^k

attribute [instance] JetPiece.fi JetPiece.fh JetPiece.di JetPiece.dh

abbrev JetPiece.State {s d k : ℕ} {model : Entry s d → ℂ} (z : JetPiece model k) :=
  RoundState z.A z.I z.H

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] [FiniteDimensional F K] [IsGalois F K]
    [Fintype (K ≃ₐ[F] K)]

structure JetInput (event : (K ≃ₐ[F] K) → Prop) (u m degree : ℕ) (W precision : ℝ) where
  s : ℕ
  d : ℕ
  t : ℕ
  τ : K →ₐ[ℚ] ℂ
  ii : F
  hii : τ (algebraMap F K ii) = Complex.I
  base : Entry s d → K
  grid : GridInput τ base u W
  model : (K ≃ₐ[F] K) → Entry s d → ℂ
  chain : ∀ g : K ≃ₐ[F] K, g ≠ 1 → event g → Nonempty (ChainData τ g base (model g) precision)
  htime : (t : ℝ) = (u : ℝ)^100
  cover : DiscCover K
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
  N : ℝ
  z : ∀ i : ↥(badSet event), JetPiece (model i.val) k
  hN : ∀ i, (Fintype.card (z i).State : ℝ) ≤ N
  hak : k+1 ≤ a
  hk : (2 : ℝ)^(precision / 3) ≤ 2^k
  hm : 0 ≤ M
  hp : 0 ≤ prec
  ht : ∀ g ∈ badSet event, arrayNorm (model g) + 1 ≤ R
  hb : (Fintype.card (↥(badSet event) × Bool) : ℝ) ≤ (2 : ℝ) ^ D
  hh : (t : ℝ) * R ^ (t - 1) ≤ (2 : ℝ) ^ amp
  hr : 0 ≤ r
  hwidth : N * r ≤ (2 : ℝ) ^ (-(bits : ℝ))
  hunit : r ≤ (2 : ℝ) ^ (-(bits : ℝ))
  hM : N * (2^k+r) ≤ M
  hM' : 2^k+r ≤ M
  hd : 0 ≤ δ
  budget : ((s : ℝ) + 2) * M ^ (s + 1) * (2 : ℝ) ^ (-(bits : ℝ)) ≤ δ
  hδ : Real.sqrt (Fintype.card (Entry s d)) * δ ≤ (2 : ℝ) ^ (-prec)
  hC : 0 ≤ C
  he : ∀ i, let ε := (1 : ℝ)/2^a; ε + (z i).ρ * (ε * 2^k + (2^k + ε) * ε) ≤ r
  hcost : ∀ i, let T := 2*((a+k+1 : ℕ) : ℝ); T+T + (z i).ρ * (T*T) ≤ C
  loss : (2 : ℝ) ^ (-prec + D + precision / 3 + amp) + (Fintype.card (↥(badSet event) × Bool) : ℝ) * (1/2^a) * R ^ t +
      Real.sqrt ((Fintype.card (ChainEntries s d t) : ℝ) *
        ((Fintype.card (↥(badSet event) × Bool) : ℝ) * ((2*((a+k+1 : ℕ) : ℝ)) *
          ((N * C) ^ (s + 2)) ^ t)) ^ 2 / (2 ^ (b+1)) ^ 2) ≤ err
  mainCost : ℝ
  dataCost : ℝ
  plane : NodePlane (↥(badSet event) × Bool) s d t (a+t*(a+s*(a+a)+a)) u mainCost dataCost
  hs : 0 < s
  hsU : (s : ℝ) ≤ u
  hmain : 0 ≤ mainCost
  hdata : 0 ≤ dataCost
  hdim : mainCost + dataCost ≤ (s : ℝ) + log d / log 2 + ((u : ℝ)^100)⁻¹
  hgap : 1 ≤ (s : ℝ) - 2 * dataCost
  assigned : ∀ i ω, AssignedSystem (plane.φ ω) plane.a
    (edgeExpense s (stationAbscissa s u) u mainCost dataCost) (z i).I (z i).H (z i).A (z i).ρ
  hbpos : 0 < (b : ℝ)
  hbw : (b : ℝ) ≤ W
  herr : err ≤ (2 : ℝ)^(-((u : ℝ)^380))
  hK : Module.finrank ℚ K ≤ m^degree
  hdisc : |(NumberField.discr K : ℝ)| ≤ ((m : ℝ)^degree)^(Module.finrank ℚ K)
  ha : a ≤ 2^u

end
end Q484.MovingCompare
