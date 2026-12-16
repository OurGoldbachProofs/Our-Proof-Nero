import Q484.ChartPhysical.PaperOriginal
import Q484.ChartPhysical.PaperOriginalBudget
import Q484.ChartPhysical.Cube
import Q484.ChartPhysical.AllPlaces
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.ChartPhysical
open Q484.Main Q484.Compression Q484.Corners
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


open Q484.FourierCut Q484.Tubes Q484.Stopping
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 80000
set_option Elab.async false
open Q484.General Q484.Criterion Q484.Tensor Q484.ReceivingFull
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000
set_option linter.unusedVariables false
def FullCube (im : K) (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (aux : ℕ → ℕ) (α : ℝ)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (height c b₁ e₁ : ℕ) (B H₀ G₁ radius rad Hw : ℝ) (padding : ℝ := 0) (paper : Bool := false) : Prop :=
    let t := baseCoordinates ℂ params good
    let g := Module.finrank K (lieSpace A.variety A.origin)
    let l := Fintype.card (Fin 1 × Letter (Fin n))
    let h := flattenShift n
    let dir := symbolDirections (shiftBasisMatrix h period t mark)
    let gen := gridGenerators (E := E) exp period t mark C
    ∃ (cc d₀ D₀ d w₀ : ℕ) (Q₀ : ℝ), k+75+⌈padding⌉₊ ≤ d₀ ∧ 1 ≤ Q₀ ∧
    EverySample (n := n) E C aux α d₀ k m ∧
    let a := d₀+2+(62*(g+1)+4)
    let expo := 3*(((g:ℝ)+5)*65)+1
    (∀ᶠ b₀ : ℕ in atTop, ∀ T : ℝ, 0 ≤ T → ∀ᶠ j in atTop,
    let R := smoothR (m j)
    let M := ⌈precision 0 (m j) (aux j) * R ^ ((d₀+1:ℕ):ℝ)⌉₊
    let N := m j ^ k
    let J := sectionOrder paper (m j) k
    let P := precision α (m j) (aux j)
    let H := ⌈precision 0 (m j) (aux j) * R^((d₀+6:ℕ):ℝ)⌉₊
    let q := ⌈P * R^(((d₀+6:ℕ):ℝ)+1+T+(k:ℝ)+70)⌉₊
    let L₁ := ⌈P * R^(((d₀+6:ℕ):ℝ)+1+T+(k:ℝ)+70+((b₀:ℝ)+1)+1)⌉₊
    0 < N ∧ ∀ [NeZero N],
    letI : NumberField (D j) := towerNumberField K (D j)
    ∃ (cut chart : Finset (FullGrid (Fin n) N)) (region : Set (Fin l → ℝ))
      (eta : ℝ),
    cut.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n) N) ∧
    chart.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n) N) ∧
    (∀ x ∉ chart, chartKeep C (Q j) (label j) x) ∧
    (∀ x ∉ cut, 3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N x)) regionᶜ) ∧
    0 < L₁ ∧ L₁ * ⌊R⌋₊ ^ 40 ≤ N ∧ L₁ ≤ m j ^ 2 ∧
    ∀ (hinj : Function.Injective (label j))
      (ho : ∀ y : fieldRows E.total (D j), N • y = 0 → ∃ x, label j x = y)
      (hfix : ∀ σ : D j ≃ₐ[K] D j, σ • (N • Q j) = N • Q j),
      let S := jetIndices l J
      let Y := JetIndex l J × FullGrid (Fin n) N
      let idx := globalJetOrder (FullGrid (Fin n) N) l J
      ∀ (r : Fin l → ℤ), (∀ i, ‖(r i : ℂ)‖ ≤ (m j:ℝ)) →
      ∀ Z : Matrix Y Y (D j),
          polynomialRowBits C params good (Q j) (label j) (h.symm (.inl ())) (shiftBlock h) idx M (((n+1)*(D₀+d+2)+2)*(M+1)*(Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) + w₀ * ⌈Real.logb 2 R⌉₊) + 1 + M/2 + 1) D₀ d Q₀ im ‖shiftDelta (shiftBasisDelta h period t mark) r‖ Z →
          (∀ σ : (D j) ≃ₐ[K] (D j),
            let ψ := (conjugateEmbedding K (D j) Ω σ).toRingHom
            let perm := fullGridPerm (label j) hinj ho (Q j) hfix σ
            ∃ (p₀ : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) (D j))
              (a : FullGrid (Fin n) N → (Fin l → ℕ) → D j),
              Z = shiftedJet S idx 1 a ∧
              retainedJets region eta L₁ H q J dir (conjugatePolynomial ψ p₀ gen) ∧
              ∀ x, chartKeep C (Q j) (label j) x →
                3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N (perm x))) regionᶜ →
                ∀ r : Fin l → ℕ, (∑ i, r i) ≤ J →
                  ψ (a x r) = holoMultiDeriv dir r (conjugatePolynomial ψ p₀ gen)
                    (fun i => (Q484.FourierCut.gridPoint (flattenOne n N (perm x)) i : ℂ)) /
                      ∏ i, ((r i).factorial : ℂ))) ∧
    ∀ (l : ℕ) (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)), ∀ᶠ j in atTop,
    CubeStage (k := k) C params good period mark Δ p place d₀ g cc (aux j) (m j)
      height c b₁ e₁ a α expo B H₀ G₁ radius rad Hw D₀ d w₀ Q₀ paper ∧ im^2 = -1 ∧
    (let R := smoothR (m j)
     let P := precision α (m j) (aux j)
     let M := ⌈precision 0 (m j) (aux j) * R^((d₀+1:ℕ):ℝ)⌉₊
     let J := sectionOrder paper (m j) k
     let deg := ((n+1)*(D₀+d+2)+2)*(M+1)
     let bits := deg*(Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) + w₀*⌈Real.logb 2 R⌉₊)+1+M/2+1
     let Hq := (bits : ℝ)*Real.log 2 + Real.log (max 1
        (Real.exp (((↑(n+1:ℕ):ℝ)*(3+Real.log Q₀)+2)*M)*Real.exp ((m j:ℝ)*R)+2))
     ∀ {F U : Type} [Field F] [NumberField F]
        (q : U → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F),
        (∀ u, (q u).totalDegree ≤ deg) →
        (∀ (ψ : F →+* ℂ) u a, ‖ψ ((q u).coeff a)‖ ≤ Real.exp Hq) →
        (discCutoff bits deg J radius rad (2*P) : ℝ) ≤ P*R^d₀ ∧
        (∀ u, ((q u).totalDegree : ℝ) ≤ P*R^d₀) ∧
        ∀ (ψ : F →+* ℂ) u, simplexMass (MvPolynomial.map ψ (q u)) ≤ (2:ℝ)^(P*R^d₀)) ∧
    let R := smoothR (m j)
    let M := ⌈precision 0 (m j) (aux j) * R ^ ((d₀+1:ℕ):ℝ)⌉₊
    let N := m j ^ k
    0 < N ∧ ∀ [NeZero N],
    letI : NumberField (D j) := towerNumberField K (D j)
    ∃ bad : Finset (FullGrid (Fin n) N),
    bad.card * ⌊R⌋₊ ^ 40 ≤ 2 * Fintype.card (FullGrid (Fin n) N) ∧
    N • Q j = restrictPoints E.total (fieldPointArrow K (D j)) R₀ ∧
    ∃ (hinj : Function.Injective (label j))
      (ho : ∀ y : fieldRows E.total (D j), N • y = 0 → ∃ x, label j x = y)
      (hfix : ∀ σ : D j ≃ₐ[K] D j, σ • (N • Q j) = N • Q j),
      let τ := (conjugateEmbedding K (D j) Ω 1).toRingHom
      ∀ {F : Type} [Fintype F] (freq : F → Fin l → ℤ),
        (∀ w i, ‖(freq w i : ℂ)‖ ≤ (m j:ℝ)) →
        let J := sectionOrder paper (m j) k
        let S := jetIndices l J
        let Y := JetIndex l J × FullGrid (Fin n) N
        let idx := globalJetOrder (FullGrid (Fin n) N) l J
        ∃ raw : F → Matrix Y Y (D j),
          (∀ w, polynomialRowBits C params good (Q j) (label j) (h.symm (.inl ())) (shiftBlock h) idx M (((n+1)*(D₀+d+2)+2)*(M+1)*(Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) + w₀ * ⌈Real.logb 2 R⌉₊) + 1 + M/2 + 1) D₀ d Q₀ im ‖shiftDelta (shiftBasisDelta h period t mark) (freq w)‖ (raw w)) ∧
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
      ∀ w (σ : D j ≃ₐ[K] D j),
        let A := (raw w * U).map (τ.comp σ.toRingEquiv.toRingHom)
        let op := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Y)
        let shift := shiftedJet S idx 1 (fun x => physicalJet (N := N) h period t mark (freq w)
          (fullGridPerm (label j) hinj ho (Q j) hfix σ x))
        ∃ D E : Matrix Y Y ℂ, A = shift + D + E ∧
          D.rank * ⌊R⌋₊^31 ≤ (2*cc+2) * Fintype.card Y ∧
          ‖op E‖ ≤ (2:ℝ)^(-(m j:ℝ)*R^padding) ∧
          ‖op D‖ ≤ ‖op A‖ + ‖op shift‖ + (2:ℝ)^(-(m j:ℝ)*R^padding)




theorem fullCube [IsAlgClosed Ω] [IsAlgClosed L] [IsUltrametricDist L]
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
    {α : ℝ} (hα : 0 < α)
    (model : sampledModelBound C params good R₀)
    (ker : ∀ z : Fin n → ℂ, exp (period z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (point : ∀ᶠ r in atTop, towerPoints K Ω ℂ E.total (towerPoints K (D r) Ω E.total (Q r)) =
      exp (((m r ^ k : ℕ) : ℂ)⁻¹ • mark))
    (labels : ∀ᶠ r in atTop, ∀ x, towerPoints K Ω ℂ E.total
      (towerPoints K (D r) Ω E.total (label r x)) =
      periodValue (exp.comp period.toLinearMap.toAddMonoidHom) (m r ^ k) x)
    (data : ∀ᶠ r in atTop,
        m r ^ k • towerPoints K (D r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) R₀ ∧
        Function.Injective (label r) ∧
        ∀ y : fieldRows E.total (D r), m r ^ k • y = 0 → ∃ x, label r x = y)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (hΔ : SectionDirectionsL (E := E) C params good Δ)
    (height c b₁ : ℕ) (H₀ G₁ radius rad Hw : ℝ) (hr : 0 < rad) (hr1 : rad ≤ 1) (padding : ℝ := 0) (paper : Bool := false) :
    FullCube (k := k) (m := m) (D := D) (Q := Q) (label := label)
      E C im p place R₀ params good period exp mark aux α Δ height c b₁ z Z H₀ G₁ radius rad Hw padding paper := by
  have samples := sampled_towerBound E eₚ v C B R₀ params good model period exp hexp onto ker
    mark hscale (show 0 < k by omega) point labels data rows
  have hI : im^2 = -1 := by
    apply (algebraMap K ℂ).injective
    rw [map_pow, him, Complex.I_sq, map_neg, map_one]
  have hk' : 0 < k := by omega
  obtain ⟨cc,d₀,D₀,d,w₀,Q₀,hpad,hQ₀,run⟩ :=
    bounded_physical_polynomial_bits E eₚ v C B R₀ params good period exp mark
      aux hscale p hn place heq rows bost f i hf hi hne hC count hggk hpos hk' hdim fw size prime Z z disc samples ⌈padding⌉₊
        ⟨fun j => sectionOrder paper (m j) k, Filter.Eventually.of_forall fun j => sectionOrder_le paper (m j) k⟩
  have hd : k+75 ≤ d₀ := by omega
  unfold FullCube
  intro t g l h dir gen
  refine ⟨cc,d₀,D₀,d,w₀,Q₀,hpad,hQ₀,everySample E C aux α d₀ hscale hk hα,?_⟩
  intro a expo
  constructor
  · have hchart := sampled_tube_chart E eₚ v C B R₀ params good period exp mark aux hscale hk' samples
    let δ := shiftBasisDelta h period t mark
    let F₀ := ∑ i, ‖δ i‖
    have hle : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U := hC.ge
    filter_upwards [polynomial_witness_grid hexp onto period params good mark f i hi C hle
      hscale hk hα.le D₀ d d₀ k Q₀ F₀] with b₀ hb₀
    intro T hT
    filter_upwards [hchart,hb₀ T hT] with j hch hw
    intro R M N J P H q L₁
    obtain ⟨hn,he,hr,hg⟩ := hw
    refine ⟨hn,?_⟩
    intro nz
    letI : NumberField (D j) := towerNumberField K (D j)
    obtain ⟨chart,hcard,hkeep,tube⟩ := hch
    obtain ⟨cut,region,hcut,hsep,hgen,hL,hpos₁,hLn,hL₂,polys⟩ := hg
    refine ⟨cut,chart,region,8 * (R ^ b₀)⁻¹,hcut,hcard,hkeep,hsep,hL,hLn,hL₂,?_⟩
    intro hinj ho hfix S Y idx r hr Z₁ hrow σ
    exact polys (F := D j) (Ω := Ω) (Q j) (label j) hinj ho hfix (tube hinj ho hfix)
      σ idx im _ Z₁ J (register_delta_bound δ r hr) (sectionOrder_le paper (m j) k) hrow.forget
  have hA : 0 ≤ ((↑(n+1:ℕ):ℝ)*(3+Real.log Q₀)+2) := by
    have hq := Real.log_nonneg hQ₀
    positivity
  intro l h
  filter_upwards [run l h,
    cubeStage C params good period mark hexp Δ hΔ p place d₀ g cc hscale hk
      height c b₁ z a α expo Z H₀ G₁ radius rad Hw D₀ d w₀ Q₀ hα le_rfl hr hr1 hd hQ₀ le_rfl paper,
    tower_candidate (V := Unit ⊕ (Option (Fin n) × ρ)) hscale hα k d₀
      ((n+1)*(D₀+d+2)+2) w₀ 1 hd _ radius rad hA hr hr1,
    paperOriginalBudget hscale n k d₀ l paper (T := padding) (by omega),
    (smooth_top.comp hscale.m_top).eventually (eventually_ge_atTop 1)] with j hrun stage masses hbits hR₁
  refine ⟨stage,hI,?_,?_⟩
  · intro R P M J deg bits Hq F U _ _ q hdeg hq
    obtain ⟨_,_,_,_,mass⟩ := masses ((m j:ℝ)*R) (by rw [pow_one])
    obtain ⟨hc,hd',hm⟩ := mass (K := ℚ) q hdeg hq
    exact ⟨(Nat.cast_le.mpr (paper_cutoff_mono (sectionOrder_le paper (m j) k) bits deg radius rad (2*P) hr hr1)).trans hc,hd',fun ψ u => hm ψ.toRatAlgHom u⟩
  intro R M N
  obtain ⟨hn,hdata⟩ := hrun
  refine ⟨hn,?_⟩
  intro nz
  letI : NumberField (D j) := towerNumberField K (D j)
  obtain ⟨bad,hbad,hQ,hinj,ho,hfix,letters⟩ := hdata
  refine ⟨bad,hbad,hQ,hinj,ho,hfix,?_⟩
  intro τ F inst freq hfreq
  have hi₀ : τ (algebraMap K (D j) im) = Complex.I :=
    ((conjugateEmbedding K (D j) Ω 1).commutes im).trans him
  obtain ⟨raw,hp,hphys,hrest⟩ := letters freq im hi₀ hfreq
  refine ⟨raw,?_,?_,?_⟩
  · exact hp
  · exact hphys
  · obtain ⟨U,hU,hR,hW⟩ := hrest
    let Y := JetIndex l (sectionOrder paper (m j) k) × FullGrid (Fin n) N
    have eqdec : (fun a b : Y => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq Y) :=
      Subsingleton.elim _ _
    rw [eqdec] at hU hR
    refine ⟨U,?_,?_,?_⟩
    · exact hU
    · exact hR
    · intro w σ
      exact paperOriginal (globalJetOrder (FullGrid (Fin n) N) l (sectionOrder paper (m j) k))
        (τ.comp σ.toRingEquiv.toRingHom) (raw w) U _ (M := M) (m := m j) (R := R)
        (T := padding) hR₁ hbad hU hbits (hphys w σ)


#print axioms fullCube
end Q484.ChartPhysical
