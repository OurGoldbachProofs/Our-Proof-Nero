import Q484.ChartPhysical.FullCube
import Q484.ChartPhysical.OriginalRows
import Q484.ChartPhysical.PaperBoxBudget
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
def BoxedCube (im : K) (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (aux : ℕ → ℕ) (α : ℝ)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (height c b₁ e₁ : ℕ) (B H₀ G₁ radius rad Hw : ℝ) (padding : ℝ := 0) (paper : Bool := false)
    : Prop :=
    let t := baseCoordinates ℂ params good
    let g := Module.finrank K (lieSpace A.variety A.origin)
    let l := Fintype.card (Fin 1 × Letter (Fin n))
    let h := flattenShift n
    let dir := symbolDirections (shiftBasisMatrix h period t mark)
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧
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
    let q := ⌈P * R^(((d₀+6:ℕ):ℝ)+1+T+(k:ℝ)+70)⌉₊
    let L₁ := ⌈P * R^(((d₀+6:ℕ):ℝ)+1+T+(k:ℝ)+70+((b₀:ℝ)+1)+1)⌉₊
    0 < N ∧ ∀ [NeZero N],
    letI : NumberField (D j) := towerNumberField K (D j)
    0 < L₁ ∧ 0 < ⌊R⌋₊ ∧ L₁ * ⌊R⌋₊ ^ 40 ≤ N ∧ L₁ ≤ m j ^ 2 ∧
    ∀ (hinj : Function.Injective (label j))
      (ho : ∀ y : fieldRows E.total (D j), N • y = 0 → ∃ x, label j x = y)
      (hfix : ∀ σ : D j ≃ₐ[K] D j, σ • (N • Q j) = N • Q j),
      ∀ {F : Type} [Fintype F] (freq : F → Fin l → ℤ),
        (∀ w i, ‖(freq w i : ℂ)‖ ≤ (m j:ℝ)) →
        let Y := JetIndex l J × FullGrid (Fin n) N
        let idx := globalJetOrder (FullGrid (Fin n) N) l J
        ∀ raw : F → Matrix Y Y (D j),
          (∀ w, polynomialRowBits C params good (Q j) (label j) (h.symm (.inl ())) (shiftBlock h) idx M (((n+1)*(D₀+d+2)+2)*(M+1)*(Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) + w₀ * ⌈Real.logb 2 R⌉₊) + 1 + M/2 + 1) D₀ d Q₀ im ‖shiftDelta (shiftBasisDelta h period t mark) (freq w)‖ (raw w)) →
    let t' := 62*(g+1)+4
    let W := (m j:ℝ)*R^((d₀+2+t'+130:ℕ):ℝ)
    ∀ U : Matrix Y Y (D j),
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (cc:ℝ)) →
      letterRates p place W (fun i : Option F => Option.elim i 1 raw * U) →
      ∀ σ : (D j) ≃ₐ[K] (D j),
        OriginalRows L₁ q cc R P T ((2:ℝ)^(P*R^((d₀+8:ℕ):ℝ))) B₀ ((2:ℝ)^W)
          (conjugateEmbedding K (D j) Ω σ).toRingHom
          (fullGridPerm (label j) hinj ho (Q j) hfix σ) dir raw U) ∧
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


theorem FullCube.boxes (im : K) (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (aux : ℕ → ℕ) (α : ℝ)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (height c b₁ e₁ : ℕ) (B H₀ G₁ radius rad Hw : ℝ) (padding : ℝ := 0) (paper : Bool := false)
    (scale : PaperScale m aux) (hα : 0 < α)
    (source : FullCube (k := k) (m := m) (D := D) (Q := Q) (label := label)
      E C im p place R₀ params good period exp mark aux α Δ height c b₁ e₁ B H₀ G₁ radius rad Hw padding paper) :
    BoxedCube (k := k) (m := m) (D := D) (Q := Q) (label := label)
      E C im p place R₀ params good period exp mark aux α Δ height c b₁ e₁ B H₀ G₁ radius rad Hw padding paper := by
  unfold BoxedCube
  intro t g l h dir
  have constants := registerPhysicalConstants period t mark
  rcases constants with ⟨Dinv,B₀,hB₀,hinv,hmat,hDinv⟩
  obtain ⟨cc,d₀,D₀,d,w₀,Q₀,hpad,hQ₀,hsamples,polys,stages⟩ := source
  refine ⟨B₀,hB₀,cc,d₀,D₀,d,w₀,Q₀,hpad,hQ₀,hsamples,?_⟩
  intro a expo
  refine ⟨?_,stages⟩
  filter_upwards [polys] with b₀ hb
  intro T hT
  filter_upwards [hb T hT,paperBoxBudget scale n k d₀ paper hα.le hT]
    with j hpoly hbudget
  intro R M N J P q L₁
  refine ⟨hpoly.1,?_⟩
  intro nz
  letI : NumberField (D j) := towerNumberField K (D j)
  obtain ⟨cut,chart,region,eta,hcut,hchart,hkeep,hsep,hL,hLn,hL₂,run⟩ := hpoly.2
  obtain ⟨hR,_,hε,hmain⟩ := hbudget
  refine ⟨hL,hR,hLn,hL₂,?_⟩
  intro hinj ho hfix F inst freq hfreq Y idx raw hrow t' W U hU hW σ
  let ψ := (conjugateEmbedding K (D j) Ω σ).toRingHom
  let perm := fullGridPerm (label j) hinj ho (Q j) hfix σ
  have hdec : (fun a b : Y => instDecidableEqProd a b) =
      (fun a b : Y => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  rw [hdec] at hU
  refine originalRows ψ perm dir (fun Z => ∃ w, raw w = Z) raw U ?_ (fun w => ⟨w,rfl⟩) hU
    (fun w i j => hW.2.1 ψ (some w) i j)
  refine originalGrid (label j) hinj ho (Q j) hfix σ (shiftBasisMatrix h period t mark) Dinv hinv hB₀ hmat hDinv
    (show 0 ≤ (2:ℝ)^W by positivity) hR hL hLn hL₂ hε hmain ψ chart cut hchart hcut hsep hkeep (fun Z => ∃ w, raw w = Z) ?_
  intro Z hz
  obtain ⟨w,rfl⟩ := hz
  obtain ⟨p₀,b,he,hjets,hgood⟩ := run hinj ho hfix (freq w) (hfreq w) (raw w) (hrow w) σ
  exact ⟨conjugatePolynomial ψ p₀ (gridGenerators (E := E) exp period t mark C),b,he,hjets,hgood⟩

#print axioms FullCube.boxes
end Q484.ChartPhysical
