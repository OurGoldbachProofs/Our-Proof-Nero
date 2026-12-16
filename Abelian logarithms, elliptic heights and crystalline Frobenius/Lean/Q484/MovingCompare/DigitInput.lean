import Q484.MovingCompare.Packing
import Q484.MovingCompare.EdgeCommon
import Q484.MovingCompare.RawInput
import Q484.Spectral.StationBudget
import Q484.MovingCompare.JetDigits
import Q484.MovingCompare.JetInput
import Q484.MovingCompare.CostRound
import Q484.Upper.ModelNorm
namespace Q484.MovingCompare
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Quant Q484.Readout Q484.Smooth
open Real NumberField Polynomial
open scoped NumberField Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] [FiniteDimensional F K] [IsGalois F K]
    [Fintype (K ≃ₐ[F] K)]

structure DigitInput (event : (K ≃ₐ[F] K) → Prop) (u m degree : ℕ) (W precision : ℝ) where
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
  z : ∀ i : ↥(badSet event), JetDigits τ i.val base precision k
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
  Γ : Type
  [hne : Nonempty Γ]
  family : StationFamily s u Γ
  hdimpos : 0 < d
  hdimU : log d / log 2 ≤ u
  diag : family.diagonals d t
  compareATG : family.comparison d t
  lower : ∀ p q r v, cartesianLength q r ≤ family.Δ {p,q,r,v}
  tree : ∀ p q r v, family.Δ {p,q,r,v} ≤
    cartesianLength p q + cartesianLength q r + cartesianLength r v
  extn : family.localExtension
  wires : family.wireValues
  packing : ∀ i, Packing s d u (Fintype.card (z i).A) (Fintype.card (z i).I) (Fintype.card (z i).H) (z i).ρ
  hbpos : 0 < (b : ℝ)
  hbw : (b : ℝ) ≤ W
  hK : Module.finrank ℚ K ≤ m^degree
  hdisc : |(NumberField.discr K : ℝ)| ≤ ((m : ℝ)^degree)^(Module.finrank ℚ K)
  ha : a ≤ 2^u

attribute [instance] DigitInput.hne

def DigitInput.raw {event : (K ≃ₐ[F] K) → Prop} {u m degree : ℕ} {W precision : ℝ}
    (v : DigitInput event u m degree W precision) :
    RawInput event u m degree W precision := by
  have ht : (v.t : ℝ) ≤ 2 * (u : ℝ)^100 := by
    rw [v.htime]
    linarith [(show 0 ≤ (u : ℝ)^100 by positivity)]
  obtain ⟨hmn,hdn,hdim,hgap⟩ := common_bounds v.family.hs v.hdimpos u
  exact {
    z := fun i => (v.z i).raw
    plane := v.family.node _ _ ((v.s : ℝ)+log v.d/log 2+((u : ℝ)^100)⁻¹-((v.s : ℝ)-1)/2) (((v.s : ℝ)-1)/2) v.hdimpos v.hdimU ht v.diag v.compareATG
    hs := v.family.hs
    hsU := v.family.hsU
    assigned := fun i ω => Classical.choice ((v.packing i).assigned (I := (v.z i).I) (H := (v.z i).H) (t := v.t) v.family v.hdimpos v.lower v.tree v.extn v.wires ω)
    s := v.s
    d := v.d
    t := v.t
    τ := v.τ
    ii := v.ii
    hii := v.hii
    base := v.base
    grid := v.grid
    htime := v.htime
    cover := v.cover
    a := v.a
    k := v.k
    b := v.b
    bits := v.bits
    M := v.M
    R := v.R
    prec := v.prec
    D := v.D
    amp := v.amp
    r := v.r
    δ := v.δ
    C := v.C
    hp0 := v.hp0
    N := v.N
    hN := v.hN
    hak := v.hak
    hk := v.hk
    hm := v.hm
    hp := v.hp
    ht := v.ht
    hb := v.hb
    hh := v.hh
    hr := v.hr
    hwidth := v.hwidth
    hunit := v.hunit
    hM := v.hM
    hM' := v.hM'
    hd := v.hd
    budget := v.budget
    hδ := v.hδ
    hC := v.hC
    he := v.he
    hcost := v.hcost
    X := v.X
    Y := v.Y
    Z := v.Z
    E := v.E
    hn := v.hn
    hR := v.hR
    hchain := v.hchain
    hY := v.hY
    hZ := v.hZ
    hprec := v.hprec
    hdepth := v.hdepth
    htail := v.htail
    mainCost := ((v.s : ℝ)+log v.d/log 2+((u : ℝ)^100)⁻¹-((v.s : ℝ)-1)/2)
    dataCost := (((v.s : ℝ)-1)/2)
    hmain := hmn
    hdata := hdn
    hdim := hdim
    hgap := hgap
    hbpos := v.hbpos
    hbw := v.hbw
    hK := v.hK
    hdisc := v.hdisc
    ha := v.ha
  }

end
end Q484.MovingCompare

