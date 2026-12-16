import Q484.MovingCompare.CostField
import Q484.MovingCompare.DigitInput
import Q484.MovingCompare.RoundBudget
import Q484.MovingCompare.CostCard
import Q484.Spectral.PlanarInput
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

structure BudgetInput (event : (K ≃ₐ[F] K) → Prop) (u m degree : ℕ) (W precision : ℝ) where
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
  prec : ℝ
  amp : ℝ
  C : ℝ
  hp0 : 0 ≤ precision
  N : ℝ
  z : ∀ i : ↥(badSet event), JetDigits τ i.val base precision k
  hN : ∀ i, (Fintype.card (RoundState (Fintype.card (z i).A) (z i).I (z i).H) : ℝ) ≤ N
  hak : k+1 ≤ a
  hk : (2 : ℝ)^(precision / 3) ≤ 2^k
  hp : 0 ≤ prec
  hh : (t : ℝ) * ((2 : ℝ)^W + 1) ^ (t - 1) ≤ (2 : ℝ) ^ amp
  hC : 0 ≤ C
  hcost : ∀ i, let T := 2*((a+k+1 : ℕ) : ℝ); T+T + (z i).ρ * (T*T) ≤ C
  Y : ℝ
  Z : ℝ
  hn : 0 ≤ N
  hY : 2*((a+k+1 : ℕ) : ℝ) ≤ (2 : ℝ)^Y
  hZ : N * C ≤ (2 : ℝ)^Z
  hprec : ((u : ℝ)+1) + precision / 3 + amp + (u : ℝ)^380 + 2 ≤ prec
  hdepth : ((u : ℝ)+1) + (W+1)*t + (u : ℝ)^380 + 2 ≤ a
  htail : (u : ℝ)*t + ((u : ℝ)+1) + Y + Z*((s+2 : ℕ) : ℝ)*t + (u : ℝ)^380 + 1 ≤ b
  hs : 0 < s
  hu : 40 ≤ (u : ℝ)
  hsize : (s : ℝ) ≤ u
  hd2 : d ≤ 2^u
  packing : ∀ i, Packing s d u (Fintype.card (z i).A) (Fintype.card (z i).I) (Fintype.card (z i).H) (z i).ρ
  hbpos : 0 < (b : ℝ)
  hbw : (b : ℝ) ≤ W
  hK : Module.finrank ℚ K ≤ m^degree
  hdisc : |(NumberField.discr K : ℝ)| ≤ ((m : ℝ)^degree)^(Module.finrank ℚ K)
  ha : a ≤ 2^u

  hNu : N ≤ (2 : ℝ)^u
  hρ : ∀ i, ((z i).ρ : ℝ) ≤ (2 : ℝ)^u
  hround : prec + ((3*u + (u+1) + (u+k+1)*(s+1) + (2*u+k+2) : ℕ) : ℝ) ≤ a

theorem BudgetInput.digits {event : (K ≃ₐ[F] K) → Prop} {u m degree : ℕ} {W precision : ℝ}
    (v : BudgetInput event u m degree W precision) {Γ : Type} (P : PlanarInput Γ)
    (hfield : Module.finrank ℚ K ≤ 2^u) : Nonempty (DigitInput event u m degree W precision) := by
  have hs : v.s ≤ u := by exact_mod_cast v.hsize
  have hw : 0 ≤ W := v.hbpos.le.trans v.hbw
  obtain ⟨bits,r,M,δ,hr,hm,hd,hwidth,hunit,hM,hM',budget,hδ,he⟩ :=
    round_budget hs v.hd2 v.hNu v.hp v.hround
  let T := P.stations v.hs v.hu v.hsize
  letI := P.inhabitedSystems
  refine ⟨{
    bits := bits
    M := M
    R := (2 : ℝ)^W + 1
    D := (u : ℝ)+1
    r := r
    δ := δ
    hm := hm
    ht := le_rfl
    hb := digit_hb event hfield
    hr := hr
    hwidth := hwidth
    hunit := hunit
    hM := hM
    hM' := hM'
    hd := hd
    budget := budget
    hδ := hδ
    he := fun i => he _ (v.hρ i)
    X := W+1
    E := (u : ℝ)*v.t
    hR := digit_hR hw
    hchain := v.grid.hchain v.t
    Γ := Γ
    family := T
    hdimpos := v.grid.hd
    hdimU := field_log_bound (Nat.cast_nonneg _) (by exact_mod_cast v.hd2)
    diag := T.diagonals_of_whole P.shared v.d v.t
    compareATG := T.comparison_of_whole P.comparison v.grid.hd v.t
    lower := P.lower
    tree := P.tree
    extn := T.localExtension_of_supportLaw P.support
    wires := T.wireValues_of_allWires P.binary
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
    prec := v.prec
    amp := v.amp
    C := v.C
    hp0 := v.hp0
    N := v.N
    z := v.z
    hN := v.hN
    hak := v.hak
    hk := v.hk
    hp := v.hp
    hh := v.hh
    hC := v.hC
    hcost := v.hcost
    Y := v.Y
    Z := v.Z
    hn := v.hn
    hY := v.hY
    hZ := v.hZ
    hprec := v.hprec
    hdepth := v.hdepth
    htail := v.htail
    packing := v.packing
    hbpos := v.hbpos
    hbw := v.hbw
    hK := v.hK
    hdisc := v.hdisc
    ha := v.ha
  }⟩

end
end Q484.MovingCompare

