import Q484.MovingCompare.RawInput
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

theorem RawInput.jets {event : (K ≃ₐ[F] K) → Prop} {u m degree : ℕ} {W precision : ℝ}
    (v : RawInput event u m degree W precision) (hu : 0 < u) :
    Nonempty (JetInput event u m degree W precision) := by
  choose models hchain hj using fun i => (v.z i).output
  let model := fun g => if h : g ∈ badSet event then models ⟨g,h⟩ else 0
  have same (i : ↥(badSet event)) : model i.val = models i := dite_eq_left i.property
  have chain (g) (hg : g ∈ badSet event) :
      Nonempty (ChainData v.τ g v.base (model g) precision) := by
    rw [same ⟨g,hg⟩]
    exact hchain ⟨g,hg⟩
  let z : ∀ i : ↥(badSet event), JetPiece (model i.val) v.k := fun i =>
    ⟨Fintype.card (v.z i).A,(v.z i).ρ,(v.z i).I,(v.z i).H,(v.z i).S,
      (v.z i).label,(v.z i).bit,(v.z i).leftCost,(v.z i).rightCost,
      (v.z i).correctionCost,(v.z i).E,by rw [same i]; exact hj i,
      (v.z i).hLeft,(v.z i).hRight,(v.z i).hMain,(v.z i).hFull,(v.z i).hFactor⟩
  have hR : 0 ≤ v.R := (by positivity : (0:ℝ) ≤ (2:ℝ)^W + 1).trans v.ht
  have ht (g) (hg : g ∈ badSet event) : arrayNorm (model g) + 1 ≤ v.R :=
    ((Classical.choice (chain g hg)).modelNorm v.hp0
      ((v.grid.control hu).2.1 (orbitEmbedding v.τ g))).trans v.ht
  refine ⟨{
    model := model
    chain := fun g hg he => chain g (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg,he⟩)
    z := z
    ht := ht
    err := (2 : ℝ)^(-((u : ℝ)^380))
    herr := le_rfl
    loss := round_loss (U := (u : ℝ)) (s := v.s) (t := v.t)
      (a := v.a) (k := v.k) (b := v.b) (precision := precision)
      hR v.hC v.hn (Nat.cast_nonneg _) v.hb v.hR (Nat.cast_nonneg _) v.hchain v.hY v.hZ
      v.hprec v.hdepth v.htail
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
    N := v.N
    hN := v.hN
    hak := v.hak
    hk := v.hk
    hm := v.hm
    hp := v.hp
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
    mainCost := v.mainCost
    dataCost := v.dataCost
    plane := v.plane
    hs := v.hs
    hsU := v.hsU
    hmain := v.hmain
    hdata := v.hdata
    hdim := v.hdim
    hgap := v.hgap
    assigned := v.assigned
    hbpos := v.hbpos
    hbw := v.hbw
    hK := v.hK
    hdisc := v.hdisc
    ha := v.ha
  }⟩

end
end Q484.MovingCompare

