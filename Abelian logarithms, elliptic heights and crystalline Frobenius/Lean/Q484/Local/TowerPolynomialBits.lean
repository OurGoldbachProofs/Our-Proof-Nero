import Q484.Local.GridLettersPolynomialBits
import Q484.Main.SampledTowerBound
import Q484.Main.GridLettersPower
import Q484.Main.SampledTower
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Main
open Q484.Readout Q484.Scales Topology
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange NumberField Q484.Local MvPolynomial Matrix Q484.PositiveSection
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 12000000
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

/-- Choose the precision exponent before the frequency cutoff. The
same correction serves the entire finite alphabet on the level. -/
theorem tower_polynomial_bits [IsAlgClosed Ω] [IsAlgClosed L] [IsUltrametricDist L]
    (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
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
    (hpos : 0 < n) (hk : 0 < k)
    (hdim : n = 2 * Module.finrank K (lieSpace A.variety A.origin))
    (fw : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F)
    (size : ∀ᶠ r in atTop, Module.finrank K (D r) ≤ (m r ^ k)^(n^2+n+1))
    (prime : ∀ᶠ r in atTop, ¬p ∣ m r ^ k) (Z : ℝ) (z : ℕ)
    (disc : ∀ᶠ r in atTop, letI : NumberField (D r) := towerNumberField K (D r)
      (Module.finrank ℚ (D r) : ℝ) + Q484.Division.rootDiscr (D r) ≤ Z*(m r:ℝ)^z)
    (sample : towerSamplingBound (k := k) (m := m) (D := D) (Q := Q) (label := label)
      E eₚ v C B R₀ params good period exp mark aux) (padding : ℕ := 0) :
    let t := baseCoordinates ℂ params good
    let g := Module.finrank K (lieSpace A.variety A.origin)
    ∃ (cc d₀ D₀ d w₀ : ℕ) (Q₀ : ℝ), k+75+padding ≤ d₀ ∧ 1 ≤ Q₀ ∧
    ∀ (F₀ : ℝ) (l : ℕ), 1 ≤ F₀ → ∀ᶠ j in atTop,
    let R := smoothR (m j)
    let L₀ := F₀ * precision 0 (m j) (aux j)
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
    ∀ (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l),
      let τ := (conjugateEmbedding K (D j) Ω 1).toRingHom
      ∀ {F : Type} [Fintype F] (J : ℕ) (_ : J ≤ m j * ⌈R⌉₊^(k+65))
        (imagRoot : K) (_ : τ (algebraMap K (D j) imagRoot) = Complex.I)
        (forms : F → Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ)
        (freq : F → Option (Fin n) → Fin n → ℤ) (a₀ : F → ℤ) (δ : F → ℂ),
        (∀ w j y, forms w j (periodMatrix period t *ᵥ y) =
          2 * Real.pi * Complex.I * ∑ k, (freq w j k : ℂ) * y k) →
        (∀ w, forms w none (t mark) = 2 * Real.pi * Complex.I * a₀ w + δ w) →
        (∀ w j k, ‖(freq w j k : ℂ)‖ ≤ L₀) → (∀ w, ‖δ w‖ ≤ L₀) →
        let S := jetIndices l J
        ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (idx : Y ≃ FullGrid (Fin n) N × ↥S),
        let b := fun w => stationJetCoeff
          (fun x : FullGrid (Fin n) N =>
            Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue (a₀ w) (freq w) x).val / N))
          (fun _ => fun j => characterDirection (forms w) (δ w) i (fun j => e j) (Pi.single j 1))
        ∃ raw : F → Matrix Y Y (D j),
          (∀ w, polynomialRowBits C params good (Q j) (label j) i e idx M (((n+1)*(D₀+d+2)+2)*(M+1)*(Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) + w₀ * ⌈Real.logb 2 R⌉₊) + 1 + M/2 + 1) D₀ d Q₀ imagRoot ‖δ w‖ (raw w)) ∧
          (∀ w,
            ∀ σ : (D j) ≃ₐ[K] (D j), ∃ M₀ E₀ : Matrix Y Y ℂ, (raw w).map (τ.comp σ.toRingEquiv.toRingHom) =
              shiftedJet S idx 1 (fun x => b w (fullGridPerm (label j) hinj ho (Q j) hfix σ x)) + M₀ + E₀ ∧
              M₀.rank ≤ bad.card * S.card ∧ ∀ y x, ‖E₀ y x‖ ≤ (1/2 : ℝ)^(M/4)) ∧
    let t' := 62*(g+1)+4
    let W := (m j:ℝ)*R^((d₀+2+t'+130:ℕ):ℝ)
    ∃ U : Matrix Y Y (D j),
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (cc:ℝ)) ∧
      letterRates p place W (fun i : Option F => Option.elim i 1 raw * U) ∧
      ∀ {n' l' : ℕ} (x : ℝ) (digits : Fin (n'*l') × Bool → ℤ → List (Option F)),
        (∀ t' y, (digits t' y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n') (l := l') x (fun i => Option.elim i 1 raw * U) digits W ((2:ℝ)^W)) := by
  intro t g
  have hg : 0 < g := by change n = 2 * g at hdim; omega
  obtain ⟨cc,ee,height,hcg,Cinc,G₀,G,hG₀,hG,selection⟩ :=
    grid_selection E eₚ v C B p hn place heq rows R₀ params good bost f i hf hi hne hC count hggk
      hpos hk g hg rfl hscale.m_top size
  obtain ⟨_,D₀,d,P,Q₀,u,hP,hQ₀,_,H,hH,a,b₀,m₀,M₁,hb₀,hM₁,_,_,r₃,_,_,
    c,a₂,a₁,C₀,C₁,hC₀,hC₁,asymp⟩ := sample
  obtain ⟨b,run⟩ := asymp.exists
  let w₀ := b*r₃+1
  let v₀ := w₀*m₀+b+2
  let d₀ := k + 75 + padding + b + w₀ + b*c + b*a₂ + b*a₁
  have hd₀ : k+75+padding ≤ d₀ := by unfold d₀; omega
  obtain ⟨C₂,hC₂,levels⟩ := run 0 ((d₀+1 : ℕ) : ℝ) le_rfl (by positivity)
  refine ⟨cc,d₀,D₀,d,w₀,Q₀,hd₀,hQ₀,?_⟩
  intro F₀ l hF
  have letters := grid_letters_polynomial_bits C params good period mark D₀ d P Q₀ u H a b₀ m₀ M₁ c a₂ a₁
    C₀ C₁ C₂ m aux F₀ l b w₀ d₀ v₀ k (d₀+2) z p ee height k cc Cinc Z G G₀
    hk hcg hdim hH (by omega) le_rfl hG hG₀ hscale (by omega) hF hC₀ hC₁ hC₂ hP hQ₀ hb₀ hM₁
    (by unfold d₀; omega) (by unfold d₀; omega) (by unfold d₀; omega)
    (by unfold d₀; omega) (by unfold d₀; omega)
  filter_upwards [levels,letters,selection,prime,disc] with j hlevel hletters hsel hp hd
  intro R L₀ M N
  obtain ⟨_,_,_,hN,_,_,dat⟩ := hlevel
  refine ⟨hN,?_⟩
  intro _
  letI : NumberField (D j) := towerNumberField K (D j)
  obtain ⟨bad,hbad,hQ,hinj,ho,hfix,sampling,_⟩ := dat
  exact ⟨bad,hbad,hQ,hinj,ho,hfix,hletters (Ω := Ω) (Q j) (label j) hinj ho hfix bad sampling
    place hp (fw (D j)) hd hg (hsel hQ hinj)⟩

end Q484.Main

