import Q484.MovingCompare.MatrixInput
import Q484.MovingCompare.LocalLayout
import Q484.MovingCompare.NetworkDegree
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

structure LayoutInput (event : (K ≃ₐ[F] K) → Prop) (u m degree : ℕ) (W precision : ℝ) where
  s : ℕ
  d : ℕ
  t : ℕ
  A : ℕ
  ρ : ℕ
  I : Type
  H : Type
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
  hak : k+1 ≤ a
  hk : (2 : ℝ)^(precision / 3) ≤ 2^k
  hm : 0 ≤ M
  hp : 0 ≤ prec
  ht : ∀ g ∈ (badSet event), arrayNorm (model g) + 1 ≤ R
  hb : (Fintype.card (↥(badSet event) × Bool) : ℝ) ≤ (2 : ℝ) ^ D
  hh : (t : ℝ) * R ^ (t - 1) ≤ (2 : ℝ) ^ amp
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
  sys : PlaneSystem (↥(badSet event) × Bool) I H s d t (a+t*(a+s*(a+a)+a)) A ρ u
  hbpos : 0 < (b : ℝ)
  hbw : (b : ℝ) ≤ W
  herr : err ≤ (2 : ℝ)^(-((u : ℝ)^380))
  hK : Module.finrank ℚ K ≤ m^degree
  hdisc : |(NumberField.discr K : ℝ)| ≤ ((m : ℝ)^degree)^(Module.finrank ℚ K)


  ha : a ≤ 2^u
  cert : ∀ i : ↥(badSet event), LocalInput τ i.val base (model i.val) precision
  layout : ∀ i, LocalLayout (cert i) A ρ k I H

theorem LayoutInput.matrices {event : (K ≃ₐ[F] K) → Prop} {u m degree : ℕ} {W precision : ℝ}
    (v : LayoutInput event u m degree W precision) (hu : 106 ≤ u) :
    Nonempty (MatrixInput event u m degree W precision) := by
  letI := v.finI
  letI := v.finH
  letI := v.decI
  letI := v.decH
  choose P Q X Y h using fun i => (v.layout i).factored
  refine ⟨{
    s := v.s
    d := v.d
    t := v.t
    A := v.A
    ρ := v.ρ
    I := v.I
    H := v.H
    S := Σ i, (v.cert i).S
    τ := v.τ
    ii := v.ii
    hii := v.hii
    base := v.base
    grid := v.grid
    model := v.model
    chain := fun g hg he => ⟨v.cert ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg,he⟩⟩⟩
    htime := v.htime
    cover := v.cover
    label := fun i w j => ⟨i,(v.layout i).label w j⟩
    c := fun z => (v.layout z.1).c z.2
    P := fun z => P z.1 z.2
    Q := fun z => Q z.1 z.2
    X := X
    Y := Y
    hc := fun z => (v.layout z.1).hc z.2
    hP := fun z => (h z.1).1 z.2
    hQ := fun z => (h z.1).2.1 z.2
    hX := fun i => (h i).2.2.1
    hY := fun i => (h i).2.2.2.1
    hF := fun z => (h z.1).2.2.2.2.1 z.2
    hT := fun i => (h i).2.2.2.2.2
    bit := fun i j w w' hw => congrArg (fun z => Sigma.mk (β := fun i => (v.cert i).S) i z)
      ((v.layout i).bit j w w' hw)
    hL := network_degree hu v.sys.hs v.htime v.ha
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
    err := v.err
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
    loss := v.loss
    sys := v.sys
    hbpos := v.hbpos
    hbw := v.hbw
    herr := v.herr
    hK := v.hK
    hdisc := v.hdisc
  }⟩

end
end Q484.MovingCompare

