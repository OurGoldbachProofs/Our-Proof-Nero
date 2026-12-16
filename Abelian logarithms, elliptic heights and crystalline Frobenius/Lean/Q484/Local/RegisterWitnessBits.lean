import Q484.Local.RegisterPolynomialBits
import Q484.Main.RegisterWitness
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Main
open Q484.Readout Q484.Scales Topology
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange NumberField Q484.Local MvPolynomial Matrix Q484.PositiveSection
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] VectorExtension.ambientTopology
set_option maxRecDepth 4096

open Q484.Upper Q484.Division
variable {K Ω L : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (eₚ : (Fin n → L) → E.ambientPoints L) (v : Fin n → L)
    {base : fieldSource K ⟶ E.total} {ρ : Type} [Fintype ρ]
    (C : RegularChart E.total base ρ) (B : ℝ)
    {k : ℕ} {m : ℕ → ℕ} {D : ℕ → IntermediateField K Ω}
    {Q : ∀ r, fieldRows E.total (D r)}
    {label : ∀ r, (Fin n → ZMod (m r ^ k)) →+ fieldRows E.total (D r)}


open Q484.MovingCompare IsDedekindDomain
open scoped Fin.CommRing


open Q484.FourierCut Q484.Tubes
def registerWitnessBits (im : K) (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (aux : ℕ → ℕ) (α : ℝ) : Prop :=
    let t := baseCoordinates ℂ params good
    let g := Module.finrank K (lieSpace A.variety A.origin)
    let l := Fintype.card (Fin 1 × Letter (Fin n))
    let h := flattenShift n
    let dir := symbolDirections (shiftBasisMatrix h period t mark)
    let K₁ := fourierRowBound dir
    let gen := gridGenerators (E := E) exp period t mark C
    ∃ (cc d₀ D₀ d w₀ : ℕ) (Q₀ : ℝ), k+75 ≤ d₀ ∧ 1 ≤ Q₀ ∧
    ∀ᶠ b₀ : ℕ in atTop, ∀ T : ℝ, 0 ≤ T → ∀ᶠ j in atTop,
    let R := smoothR (m j)
    let M := ⌈precision 0 (m j) (aux j) * R ^ ((d₀+1:ℕ):ℝ)⌉₊
    let N := m j ^ k
    let J := m j * ⌈R⌉₊^(k+65)
    let P := precision α (m j) (aux j)
    let H := ⌈precision 0 (m j) (aux j) * R^((d₀+6:ℕ):ℝ)⌉₊
    let q := ⌈P * R^(((d₀+6:ℕ):ℝ)+1+T+(k:ℝ)+70)⌉₊
    let L₁ := ⌈P * R^(((d₀+6:ℕ):ℝ)+1+T+(k:ℝ)+70+((b₀:ℝ)+1)+1)⌉₊
    let Wmax := (2:ℝ)^((m j:ℝ)*R^((d₀+10:ℕ):ℝ))
    0 < N ∧ ∀ [NeZero N],
    letI : NumberField (D j) := towerNumberField K (D j)
    ∃ (bad cut chart : Finset (FullGrid (Fin n) N)) (region : Set (Fin l → ℝ))
      (eta : ℝ),
    cut.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n) N) ∧
    chart.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n) N) ∧
    (∀ x ∉ chart, chartKeep C (Q j) (label j) x) ∧
    (∀ x ∉ cut, 3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N x)) regionᶜ) ∧
    0 < L₁ ∧ L₁ * ⌊R⌋₊ ^ 40 ≤ N ∧ L₁ ≤ m j ^ 2 ∧
    (∀ c : ℕ, c ≤ ⌈R⌉₊^2 →
      let mass := (2*(m j:ℝ)^2+1)^l*(2:ℝ)^H
      mass^c ≤ Wmax ∧ (c:ℝ)*(1/2:ℝ)^q*(mass*(1+K₁*L₁)^J+(1/2:ℝ)^q)^(c-1) ≤ (2:ℝ)^(-3*P)) ∧
    bad.card * ⌊R⌋₊ ^ 40 ≤ 2 * Fintype.card (FullGrid (Fin n) N) ∧
    N • Q j = restrictPoints E.total (fieldPointArrow K (D j)) R₀ ∧
    ∃ (hinj : Function.Injective (label j))
      (ho : ∀ y : fieldRows E.total (D j), N • y = 0 → ∃ x, label j x = y)
      (hfix : ∀ σ : D j ≃ₐ[K] D j, σ • (N • Q j) = N • Q j),
      let τ := (conjugateEmbedding K (D j) Ω 1).toRingHom
      ∀ {Ξ β : Type} {d' : ℕ}
          (e : Fin d' ≃ Fin k × β × Fin l) (b : Ξ → Fin d' → ℤ),
        (∀ w i, ‖(b w i : ℂ)‖ ≤ (m j:ℝ)) →
        let F := Ξ × (Fin k × β)
        let freq := fun (w : F) (i : Fin l) => -b w.1 (e.symm (w.2.1,w.2.2,i))
        let S := jetIndices l J
        let Y := JetIndex l J × FullGrid (Fin n) N
        let idx := globalJetOrder (FullGrid (Fin n) N) l J
        ∃ raw : F → Matrix Y Y (D j),
          (∀ w, polynomialRowBits C params good (Q j) (label j) (h.symm (.inl ())) (shiftBlock h) idx M (((n+1)*(D₀+d+2)+2)*(M+1)*(Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) + w₀ * ⌈Real.logb 2 R⌉₊) + 1 + M/2 + 1) D₀ d Q₀ im ‖shiftDelta (shiftBasisDelta h period t mark) (freq w)‖ (raw w)) ∧
          (∀ σ : (D j) ≃ₐ[K] (D j),
            let ψ := (conjugateEmbedding K (D j) Ω σ).toRingHom
            let perm := fullGridPerm (label j) hinj ho (Q j) hfix σ
            ∀ w : F, ∃ (p₀ : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) (D j))
              (a : FullGrid (Fin n) N → (Fin l → ℕ) → D j),
              raw w = shiftedJet S idx 1 a ∧
              retainedJets region eta L₁ H q J dir (conjugatePolynomial ψ p₀ gen) ∧
              ∀ x, chartKeep C (Q j) (label j) x →
                3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N (perm x))) regionᶜ →
                ∀ r : Fin l → ℕ, (∑ i, r i) ≤ J →
                  ψ (a x r) = holoMultiDeriv dir r (conjugatePolynomial ψ p₀ gen)
                    (fun i => (Q484.FourierCut.gridPoint (flattenOne n N (perm x)) i : ℂ)) /
                      ∏ i, ((r i).factorial : ℂ)) ∧
          (∀ w,
            ∀ σ : (D j) ≃ₐ[K] (D j), ∃ M₀ E₀ : Matrix Y Y ℂ, (raw w).map (τ.comp σ.toRingEquiv.toRingHom) =
              shiftedJet S idx 1 (fun x => physicalJet (N := N) h period t mark (freq w)
                (fullGridPerm (label j) hinj ho (Q j) hfix σ x)) + M₀ + E₀ ∧
              M₀.rank ≤ bad.card * S.card ∧ ∀ y x, ‖E₀ y x‖ ≤ (1/2 : ℝ)^(M/4)) ∧
    let t' := 62*(g+1)+4
    let W := (m j:ℝ)*R^((d₀+2+t'+130:ℕ):ℝ)
    ∃ U : Matrix Y Y (D j),
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (cc:ℝ)) ∧
      letterRates p place W (fun i : Option F => Option.elim i 1 raw * U) ∧
      ∀ {n' l' : ℕ} (x : ℝ) (digits : Fin (n'*l') × Bool → ℤ → List (Option F)),
        (∀ t' y, (digits t' y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n') (l := l') x (fun i => Option.elim i 1 raw * U) digits W ((2:ℝ)^W))

/-- Each algebraic letter, its principal approximation, the simultaneous
Fourier bounds at every conjugate and the common arithmetic correction. -/
theorem register_witness_bits [IsAlgClosed Ω] [IsAlgClosed L] [IsUltrametricDist L]
    (im : K) (him : algebraMap K ℂ im = Complex.I)
    (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (aux : ℕ → ℕ) (hscale : PaperScale m aux)
    (p : ℕ) [Fact p.Prime] (hn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K L))
    (rows : receivingRows E eₚ v C.U C.coord B k m D Q label)
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; bostPeriods E)
    {Idx : Type} [Fintype Idx] (f : A.variety.left ⟶ space Idx K) (i : Idx)
    [IsClosedImmersion f] (hf : f ≫ projection Idx K = A.variety.hom)
    (hi : f ⁻¹ᵁ U K i ≠ ⊥) (hne : Nonempty (f ⁻¹ᵁ U K i))
    (hC : C.U = E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i))
    (count : powerTorsionSource K Ω) (hggk : GGKComparison (K := K) A)
    (hpos : 0 < n) (hk : 2 ≤ k)
    (hdim : n = 2 * Module.finrank K (lieSpace A.variety A.origin))
    (fw : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F)
    (size : ∀ᶠ r in atTop, Module.finrank K (D r) ≤ (m r ^ k)^(n^2+n+1))
    (prime : ∀ᶠ r in atTop, ¬p ∣ m r ^ k) (Z : ℝ) (z : ℕ)
    (disc : ∀ᶠ r in atTop, letI : NumberField (D r) := towerNumberField K (D r)
      (Module.finrank ℚ (D r) : ℝ) + Q484.Division.rootDiscr (D r) ≤ Z*(m r:ℝ)^z)
    {α : ℝ} (hα : 0 ≤ α)
    (sample : towerSamplingBound (k := k) (m := m) (D := D) (Q := Q) (label := label)
      E eₚ v C B R₀ params good period exp mark aux) :
    registerWitnessBits (k := k) (m := m) (D := D) (Q := Q) (label := label) E C im p place R₀ params good period exp mark aux α := by
  have hk' : 0 < k := by omega
  obtain ⟨cc,d₀,D₀,d,w₀,Q₀,hd,hQ₀,run⟩ := register_polynomial_bits E eₚ v C B im him R₀ params good period exp mark
    aux hscale p hn place heq rows bost f i hf hi hne hC count hggk hpos hk' hdim fw size prime Z z disc sample
  unfold registerWitnessBits
  intro t g l h dir K₁ gen
  have hchart := sampled_tube_chart E eₚ v C B R₀ params good period exp mark aux hscale hk' sample
  let δ := shiftBasisDelta h period t mark
  let F₀ := ∑ i, ‖δ i‖
  have hle : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U := hC.ge
  have hK : 0 ≤ K₁ := (fourierRowBound_spec dir).1.le
  refine ⟨cc,d₀,D₀,d,w₀,Q₀,hd,hQ₀,?_⟩
  filter_upwards [polynomial_witness_grid hexp onto period params good mark f i hi C hle
    hscale hk hα D₀ d d₀ k Q₀ F₀] with b₀ hb₀
  intro T hT
  filter_upwards [run l h,hchart,hb₀ T hT,eventual_orbit_grid_bounds_strong hscale hK l k d₀ hd hα hT]
    with j hrun hch hw hmass
  intro R M N J P H q L₁ Wmax
  obtain ⟨hN,dat⟩ := hrun
  refine ⟨hN,?_⟩
  intro nz
  letI : NumberField (D j) := towerNumberField K (D j)
  obtain ⟨bad,hbad,hQ,hinj,ho,hfix,letters⟩ := dat
  obtain ⟨chart,hcard,hkeep,tube⟩ := hch
  obtain ⟨hn,he,hr,hg⟩ := hw
  obtain ⟨cut,region,hcut,hsep,hgen,hL,hpos₁,hLn,hL₂,polys⟩ := hg
  refine ⟨bad,cut,chart,region,8 * (R ^ b₀)⁻¹,hcut,hcard,hkeep,hsep,hL,hLn,hL₂,?_,hbad,hQ,hinj,ho,hfix,?_⟩
  · exact fun c hc => hmass c L₁ J hc hL₂ (Nat.le_succ _)
  intro τ Ξ β d' e b hb F freq S Y idx
  obtain ⟨raw,hpoly,hz,U,hU,hrates,words⟩ := letters e b hb
  refine ⟨raw,hpoly,?_,hz,U,hU,hrates,words⟩
  intro σ ψ perm w
  have hδ : ‖shiftDelta δ (freq w)‖ ≤ F₀ * precision 0 (m j) (aux j) := by
    apply register_delta_bound
    intro i
    simpa only [freq,Int.cast_neg,norm_neg] using hb w.1 (e.symm (w.2.1,w.2.2,i))
  exact polys (F := D j) (Ω := Ω) (Q j) (label j) hinj ho hfix (tube hinj ho hfix) σ idx im _
    (raw w) J hδ le_rfl (hpoly w).forget

end Q484.Main
