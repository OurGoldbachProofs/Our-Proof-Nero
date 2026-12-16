import Q484.Main.JetInstalledExclusion
import Q484.Main.ArithmeticTowers
import Q484.NodeVary.TowerPointSelection
import Q484.NodeVary.JetSectionWord
import Q484.PositiveSection.ZeroReceiveRowsTower
import Q484.Upper.RegisterCorrectionBits
import Q484.ReceivingFull.Counts
import Q484.Local.PlaceEmbedding
namespace Q484.Main
open Q484.Division Q484.Upper Q484.General Q484.Quant Q484.Scales Filter
open Q484.Local Q484.Tensor Q484.Main Q484.Stopping
open scoped Classical NumberField
open Q484.Compression IsDedekindDomain Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral

set_option maxRecDepth 12000
set_option Elab.async false
set_option exponentiation.threshold 1100
set_option linter.unusedVariables false

open Q484.PositiveSection

open Q484.FourierCut Q484.Corners Q484.Arch Q484.MovingCompare
open scoped Fin.CommRing
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct
open Q484.FourierCut Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.TangentBase Q484.Scales
open Q484.NodeVary Q484.ReceivingFull
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 50000
open Q484.Projection Q484.AddChange Q484.Spread
set_option maxHeartbeats 3800000

variable {K Ω : Type} [Field K] [nf : NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [ac : IsAlgClosure K Ω] {A : AbelianVariety K}
    {n : ℕ} [Nonempty (Fin n)]
    {M : Type} [NontriviallyNormedField M] [CharZero M] [Algebra K M]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]

include ac nf in
theorem jet_arithmetic_exclusion [IsAlgClosed M] [IsUltrametricDist M] [CompleteSpace M]
    (E : VectorExtension A) (R : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (basis : Module.Basis (Fin n) ℤ exp.ker)
    (f : MvPolynomial (Fin n) ℚ) (p : ℕ) [Fact p.Prime]
    [NormedAlgebra ℚ_[p] M] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (eₚ : (Fin n → M) → E.ambientPoints M)
    (log : E.points →+ (Fin n → M)) (hlog : E.normalizedLog p params log)
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J] (C : RegularChart E.total base J) (H : ℝ)
    (hn : ‖(p : M)‖ = (p : ℝ)⁻¹)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K M))
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; bostPeriods E)
    {Idx : Type} [Fintype Idx] (F : A.variety.left ⟶ space Idx K) (i₀ : Idx)
    [IsClosedImmersion F] (hf : F ≫ projection Idx K = A.variety.hom)
    (hi₀ : F ⁻¹ᵁ U K i₀ ≠ ⊥) (hne : Nonempty (F ⁻¹ᵁ U K i₀))
    (hC : C.U = E.projection.left ⁻¹ᵁ (F ⁻¹ᵁ U K i₀))
    (count : letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K; powerTorsionSource K Ω)
    (hggk : GGKComparison (K := K) A)
    (hpos : 0 < n) (hdim : n = 2 * Module.finrank K (lieSpace A.variety A.origin))
    (fw : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F)
    (hsil : SilvermanHeight (K := K) A)
    (hU : IsAffineOpen C.U)
    (gen : letI := (sectionConstants C).toAlgebra
           ∀ s : Γ(E.total.left,C.U), ∃ q : MvPolynomial J K, aeval C.coord q = s)
    (hH : 0 < H) (δ : ℝ) (hδ : 0 < δ) (hd1 : δ ≤ 1)
    (zero : eₚ 0 = 0)
    (add : ∀ a b : Fin n → M, ‖a‖ ≤ δ → ‖b‖ ≤ δ → eₚ (a+b) = eₚ a + eₚ b)
    (ctrl : jetControl E params good eₚ C H δ)
    (hv : ‖log R‖ < δ/2)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (T : ImageTarget) (hT : T.ordinary) (embedding : ℝ × ℝ → T.Y)
    (iso : ∀ x y, T.dist (embedding x) (embedding y) = cartesianLength x y)
    (data : arithmeticTower (Ω := Ω) E R params good exp basis f p place eₚ (log R) C H) :
    aeval (log R) f ≠ 0 := by
  intro vanish
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  obtain ⟨i,S,e,u,a,c,j,q,hi,hiC,hS,hk,hb,hτ,ker,hu,hU₁,he,hcmp,ha,read,hN,hD,h,
    L,hfin,hnorm,enum,hiL,roots,size,hfield,grow,Q,label,hQ,hl,hdata,rows,scales,sampling,boxes,stable,tests⟩ := data
  letI : ∀ r, FiniteDimensional K (L r) := hfin
  letI : ∀ r, Normal K (L r) := hnorm
  letI : ∀ r, Fintype (L r ≃ₐ[K] L r) := enum
  let k := Fintype.card (Fin n) * max 2 f.totalDegree
  let d := Fintype.card (Fin k → Letter (Fin n))
  let b := 100*d*k
  let g := Module.finrank K (lieSpace A.variety A.origin)
  have hg : 0 < g := Nat.pos_of_ne_zero (fun hzero => by
    rw [show Module.finrank K (lieSpace A.variety A.origin) = 0 from hzero,mul_zero] at hdim
    exact hpos.ne' hdim)
  have hk₀ : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) hk
  have hα : 0 < 1/(b:ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hb)
  obtain ⟨Δ,P₁,hP,hDir,hΔ,b₀,Hw,hG,words⟩ := jetSectionWord (E := E) C hU params good gen
  obtain ⟨Bbad,receive⟩ := zeroReceiveRowsTower E eₚ (log R) C H rows
  obtain ⟨c₀,e₀,height,hcg,Cinc,H₀,G₀,_,_,selection⟩ :=
    towerPointSelection E eₚ (log R) C H p hn place heq rows R params good bost F i₀ hf hi₀ hne hC
      count hggk hpos hk₀ g hg rfl scales hsil (le_refl (65:ℝ)) size hdata
  obtain ⟨D₁,hDM,cc,d₀,D₂,d',w₀,Q₀,hd,hQ₀,system⟩ :=
    registerCorrectionBits E C i p place R params good e u (fun r => degree b r (j r)) (1/(b:ℝ))
      scales hk boxes
  obtain ⟨j₀,atStage⟩ := system.exists
  let cost := ((d₀+6:ℕ):ℝ)+1+0+(k:ℝ)+70+((j₀:ℝ)+1)+1+20
  have registers := atStage 0 le_rfl cost le_rfl
  let B := Q484.Division.divisionBoundConstant K S
  let e₁ := k * (Fintype.card (Fin n)^2+Fintype.card (Fin n)+1+1)
  have hC' : (E.projection.left ≫ F) ⁻¹ᵁ U K i₀ ≤ C.U := by rw [hC]; exact le_rfl
  have exclude := jet_installed_exclusion hexp onto e params good F i₀ hi₀ C hC'
    (stage := j) (dim := d) (den := b) hk rfl rfl (h.mono fun _ h₁ => h₁.stage)
    scales hα d₀ hd f a ker Δ hΔ P₁ hP p u _ c (tests 4) place hDir
    cc g (receivingCount n c₀) e₁ height b₀ B H₀ G₀ H δ Hw hδ hd1 D₂ d' w₀ Q₀ hQ₀
    targets ord ext flux T hT embedding iso
  obtain ⟨r,hexclude,hregisters,hrecv,hsel,hgrow,hsize,hcounts,hm⟩ :=
    (exclude.and (registers.and (receive.and (selection.and (grow.and (size.and
      ((eventually_counts scales.m_top place n hk₀ c₀ Bbad).and
        (scales.m_top.eventually (eventually_ge_atTop 2))))))))).exists
  let t := baseCoordinates ℂ params good
  let sys := stageSystem k (2*Real.pi*Complex.I) (scaledPeriod e t (2*Real.pi*Complex.I))
    (t u) d (level b d) (cutoff b) r (j r)
  let m₀ := sampledIndex sys (primeWindowSet (window b r (j r))) (q r)
  let N := m₀^k
  let B₀ := ⌈Q484.Scales.X m₀^3⌉₊
  let β := Fin B₀
  let l := Fintype.card (Fin 1 × Letter (Fin n))
  let P₂ := ↥((fullSelectionIndices (Fin k) (β × Fin l))ᶜ)
  let full := collapsedFull P₂ (Fin k → β)
  have hx : 0 < Q484.Scales.X m₀ :=
    div_pos (Real.log_pos (by exact_mod_cast (show 1 < m₀ from hm))) (Real.log_pos (by norm_num))
  have hβ : 0 < B₀ := Nat.ceil_pos.mpr (pow_pos hx _)
  letI : Nonempty β := ⟨⟨0,hβ⟩⟩
  letI nz : NeZero N := ⟨(show 0 < N from hexclude.1).ne'⟩
  letI nf₁ : NumberField (L r) := towerNumberField K (L r)
  obtain ⟨v,hv₁⟩ := Q484.Division.placesAbove_nonempty (F := ↥(L r)) (NeZero.ne place)
  letI : Nonempty ↥(primesOverFinset place (𝓞 (L r))) := ⟨⟨v,hv₁⟩⟩
  let σ₀ := conjugateEmbedding K (L r) Ω 1
  letI : Nonempty (L r →ₐ[K] ℂ) := ⟨σ₀⟩
  obtain ⟨σ,_,hσ⟩ := Q484.Local.placeEmbedding K (L r) M p hn place heq
  obtain ⟨bShift,accept,haccept,ry,hmarked,rx⟩ := hrecv σ
  obtain ⟨hpoint₀,hpoint,sel⟩ := @hsel nz nf₁
  obtain ⟨hsmall,hlarge,hq₁,hnq,hbad,hall⟩ := hcounts
  have raised := raise_selection hsmall hlarge sel
  have degreeBound : Module.finrank K (L r) ≤ N^(Fintype.card (Fin n)^2+Fintype.card (Fin n)+1) := hsize
  rw [Fintype.card_fin] at degreeBound
  have ht₁ := hall (F := ↥(L r)) degreeBound
  obtain ⟨W,hdeg,hw,hwA,hjet⟩ := words (L r)
  obtain ⟨S₀,_,_,run⟩ := @hexclude.2.2 nz
  obtain ⟨_,_,_,hinj,ho,hfix,ζ,hζ,hroot,letters⟩ := hregisters.2
  let idx : Fin (k*(B₀*l)) ≃ Fin k × β × Fin l := Fintype.equivOfCardEq
    (by simp only [Fintype.card_prod, Fintype.card_fin, β])
  let coord : Fin (l^k*B₀^k) ≃ ↥full × (Fin k → Letter (Fin n)) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_congr (collapsedEquiv P₂ (Fin k → β))]
      simp only [l, β, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, mul_one, mul_comm])
  have hsteps : 0 < l^k*B₀^k := Nat.mul_pos (pow_pos Fintype.card_pos _) (pow_pos hβ _)
  have raw := letters idx coord (gridActive (s := gridS k m₀)) S₀ hsteps
  have hTor : Fintype.card (Fin n → ZMod N) = N^(2*g) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, hdim]
  exact run σ₀ i hi ζ hζ.pow_eq_one hroot D₁ hDM idx coord (label r) hinj ho (Q r) hfix
    _ _ _ _ raw σ hσ ctrl log hlog R bShift accept zero hmarked add IsUltrametricDist.norm_add_le_max
    hv ry hH rx raised hg hTor (hcg.trans (receivingCount_ge n c₀)) hgrow.2
    W hdeg hw hwA hG (hjet (label r)) _ hpoint₀ hpoint N hq₁ ht₁ (haccept N hbad)
    (fw (L r)) hnq le_rfl vanish

end Q484.Main
#print axioms Q484.Main.jet_arithmetic_exclusion
