import Q484.Local.PhysicalPolynomialBits
import Q484.Main.SampledTowerBound
import Q484.Main.PhysicalLetters
import Q484.Smooth.GlobalShiftMagnitude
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

/-- Integral frequencies of size at most the sampled index require no extra analytic bounds. -/
theorem bounded_physical_polynomial_bits [IsAlgClosed Ω] [IsAlgClosed L] [IsUltrametricDist L]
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
      E eₚ v C B R₀ params good period exp mark aux) (padding : ℕ := 0)
    (order : {f : ℕ → ℕ // ∀ᶠ j in atTop, f j ≤ m j * ⌈smoothR (m j)⌉₊^(k+65)} :=
      ⟨fun j => m j * ⌈smoothR (m j)⌉₊^(k+65), Filter.Eventually.of_forall fun _ => le_rfl⟩) :
    let t := baseCoordinates ℂ params good
    let g := Module.finrank K (lieSpace A.variety A.origin)
    ∃ (cc d₀ D₀ d w₀ : ℕ) (Q₀ : ℝ), k+75+padding ≤ d₀ ∧ 1 ≤ Q₀ ∧
    ∀ (l : ℕ) (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)), ∀ᶠ j in atTop,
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
      ∀ {F : Type} [Fintype F] (freq : F → Fin l → ℤ)
        (imagRoot : K) (_ : τ (algebraMap K (D j) imagRoot) = Complex.I),
        (∀ w i, ‖(freq w i : ℂ)‖ ≤ (m j:ℝ)) →
        let J := order.val j
        let S := jetIndices l J
        let Y := JetIndex l J × FullGrid (Fin n) N
        let idx := globalJetOrder (FullGrid (Fin n) N) l J
        ∃ raw : F → Matrix Y Y (D j),
          (∀ w, polynomialRowBits C params good (Q j) (label j) (h.symm (.inl ())) (shiftBlock h) idx M (((n+1)*(D₀+d+2)+2)*(M+1)*(Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) + w₀ * ⌈Real.logb 2 R⌉₊) + 1 + M/2 + 1) D₀ d Q₀ imagRoot ‖shiftDelta (shiftBasisDelta h period t mark) (freq w)‖ (raw w)) ∧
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
        Nonempty (WordSize (n := n') (l := l') x (fun i => Option.elim i 1 raw * U) digits W ((2:ℝ)^W)) := by
  intro t g
  obtain ⟨cc,d₀,D₀,d,w₀,Q₀,hd,hQ₀,run⟩ := physical_polynomial_bits E eₚ v C B R₀ params good period exp mark
    aux hscale p hn place heq rows bost f i hf hi hne hC count hggk hpos hk hdim fw size prime Z z disc sample padding order
  refine ⟨cc,d₀,D₀,d,w₀,Q₀,hd,hQ₀,?_⟩
  intro l h
  let δ := shiftBasisDelta h period t mark
  let A₀ := ∑ i, ‖δ i‖
  have hA : ∀ i, ‖δ i‖ ≤ A₀ :=
    fun i => Finset.single_le_sum (f := fun i => ‖δ i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  let F₀ := max 1 ((l:ℝ)*A₀)
  have hF : 1 ≤ F₀ := le_max_left _ _
  filter_upwards [run F₀ l hF] with j hrun
  intro R M N
  obtain ⟨hN,dat⟩ := hrun
  refine ⟨hN,?_⟩
  intro _
  let _ : NumberField (D j) := towerNumberField K (D j)
  obtain ⟨bad,hbad,hQ,hinj,ho,hfix,letters⟩ := dat
  refine ⟨bad,hbad,hQ,hinj,ho,hfix,?_⟩
  intro τ F _ freq imagRoot himag hb
  have hprec : precision 0 (m j) (aux j) = (m j:ℝ) := by simp [precision]
  have hL : (m j:ℝ) ≤ F₀ * precision 0 (m j) (aux j) := by
    rw [hprec]
    exact le_mul_of_one_le_left (by positivity) hF
  have hD : (l:ℝ)*(m j:ℝ)*A₀ ≤ F₀ * precision 0 (m j) (aux j) := by
    rw [hprec,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  obtain ⟨hm,hδ⟩ := globalShiftMagnitude h δ freq (by positivity) hb hA hL hD
  exact letters h freq imagRoot himag hm hδ

end Q484.Main

