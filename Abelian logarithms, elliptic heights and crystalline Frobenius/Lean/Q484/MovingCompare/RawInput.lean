import Q484.MovingCompare.JetRaw
import Q484.MovingCompare.JetInput
import Q484.MovingCompare.CostRound
import Q484.Upper.ModelNorm
namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Q484.Quant Q484.Readout Q484.Smooth
open Real NumberField Polynomial
open scoped NumberField Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] [FiniteDimensional F K] [IsGalois F K]
    [Fintype (K ≃ₐ[F] K)]

structure RawInput (event : (K ≃ₐ[F] K) → Prop) (u m degree : ℕ) (W precision : ℝ) where
  s : ℕ
  d : ℕ
  t : ℕ
  τ : K →ₐ[ℚ] ℂ
  ii : F
  hii : τ (algebraMap F K ii) = Complex.I
  base : Entry s d → K
  grid : GridInput τ base u W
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
  hp0 : 0 ≤ precision
  N : ℝ
  z : ∀ i : ↥(badSet event), JetRaw τ i.val base precision k
  hN : ∀ i, (Fintype.card (RoundState (Fintype.card (z i).A) (z i).I (z i).H) : ℝ) ≤ N
  hak : k+1 ≤ a
  hk : (2 : ℝ)^(precision / 3) ≤ 2^k
  hm : 0 ≤ M
  hp : 0 ≤ prec
  ht : (2 : ℝ)^W + 1 ≤ R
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
  X : ℝ
  Y : ℝ
  Z : ℝ
  E : ℝ
  hn : 0 ≤ N
  hR : R ≤ (2 : ℝ)^X
  hchain : sqrt (Fintype.card (ChainEntries s d t)) ≤ (2 : ℝ)^E
  hY : 2*((a+k+1 : ℕ) : ℝ) ≤ (2 : ℝ)^Y
  hZ : N * C ≤ (2 : ℝ)^Z
  hprec : D + precision / 3 + amp + (u : ℝ)^380 + 2 ≤ prec
  hdepth : D + X*t + (u : ℝ)^380 + 2 ≤ a
  htail : E + D + Y + Z*((s+2 : ℕ) : ℝ)*t + (u : ℝ)^380 + 1 ≤ b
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
    (edgeExpense s (stationAbscissa s u) u mainCost dataCost) (z i).I (z i).H (Fintype.card (z i).A) (z i).ρ
  hbpos : 0 < (b : ℝ)
  hbw : (b : ℝ) ≤ W
  hK : Module.finrank ℚ K ≤ m^degree
  hdisc : |(NumberField.discr K : ℝ)| ≤ ((m : ℝ)^degree)^(Module.finrank ℚ K)
  ha : a ≤ 2^u

end
end Q484.MovingCompare
