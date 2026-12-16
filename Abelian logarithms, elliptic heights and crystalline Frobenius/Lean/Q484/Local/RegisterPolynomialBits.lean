import Q484.Local.BoundedPolynomialBits
import Q484.Main.SampledTowerBound
import Q484.Main.RelabelWord
import Q484.Main.BoundedPhysical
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

theorem relabel_letter_bits_rates {F X G T : Type} [Field F] [NumberField F] [Algebra K F]
    [DecidableEq X] [Fintype X] {p : ℕ} [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] {W : ℝ} (raw : G → Matrix X X F)
    (U : Matrix X X F) (pick : T → G)
    (h : letterRates p place W (fun i : Option G => Option.elim i 1 raw * U)) :
    letterRates p place W (fun i : Option T => Option.elim i 1 (raw ∘ pick) * U) := by
  obtain ⟨hv,ha,J,hJ,hcost,hclear⟩ := h
  refine ⟨?_,?_,J,hJ,hcost,?_⟩
  · intro v i j k
    cases i with
    | none => exact hv v none j k
    | some a => exact hv v (some (pick a)) j k
  · intro τ i j k
    cases i with
    | none => exact ha τ none j k
    | some a => exact ha τ (some (pick a)) j k
  · intro i j k
    cases i with
    | none => exact hclear none j k
    | some a => exact hclear (some (pick a)) j k

/-- A common correction for all register frequencies of the marked tower. -/
theorem register_polynomial_bits [IsAlgClosed Ω] [IsAlgClosed L] [IsUltrametricDist L]
    (im : K) (him : algebraMap K ℂ im = Complex.I)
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
      E eₚ v C B R₀ params good period exp mark aux) :
    let t := baseCoordinates ℂ params good
    let g := Module.finrank K (lieSpace A.variety A.origin)
    ∃ (cc d₀ D₀ d w₀ : ℕ) (Q₀ : ℝ), k+75 ≤ d₀ ∧ 1 ≤ Q₀ ∧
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
      ∀ {Ξ β : Type} {d' : ℕ}
          (e : Fin d' ≃ Fin k × β × Fin l) (b : Ξ → Fin d' → ℤ),
        (∀ w i, ‖(b w i : ℂ)‖ ≤ (m j:ℝ)) →
        let F := Ξ × (Fin k × β)
        let freq := fun (w : F) (i : Fin l) => -b w.1 (e.symm (w.2.1,w.2.2,i))
        let J := m j * ⌈R⌉₊^(k+65)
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
      ∀ {n' l' : ℕ} (x : ℝ) (digits : Fin (n'*l') × Bool → ℤ → List (Option F)),
        (∀ t' y, (digits t' y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n') (l := l') x (fun i => Option.elim i 1 raw * U) digits W ((2:ℝ)^W)) := by
  intro t g
  obtain ⟨cc,d₀,D₀,d,w₀,Q₀,hd,hQ₀,run⟩ := bounded_physical_polynomial_bits E eₚ v C B R₀ params good period exp mark
    aux hscale p hn place heq rows bost f i hf hi hne hC count hggk hpos hk hdim fw size prime Z z disc sample
  refine ⟨cc,d₀,D₀,d,w₀,Q₀,hd,hQ₀,?_⟩
  intro l h
  filter_upwards [run l h] with j hrun
  intro R M N
  obtain ⟨hN,dat⟩ := hrun
  refine ⟨hN,?_⟩
  intro _
  let _ : NumberField (D j) := towerNumberField K (D j)
  obtain ⟨bad,hbad,hQ,hinj,ho,hfix,letters⟩ := dat
  refine ⟨bad,hbad,hQ,hinj,ho,hfix,?_⟩
  intro τ Ξ β d' e b hb F freq
  have hτ : τ (algebraMap K (D j) im) = Complex.I :=
    ((conjugateEmbedding K (D j) Ω 1).commutes im).trans him
  have hfq (w : F) (i : Fin l) : ‖(freq w i : ℂ)‖ ≤ (m j:ℝ) := by
    simp only [freq,Int.cast_neg,norm_neg]
    exact hb _ _
  obtain ⟨G,inst,ϕ,pick,hϕ,hpick⟩ := finite_frequencies freq hfq
  obtain ⟨raw,hpoly,hz,U,hU,hrates,words⟩ := letters ϕ im hτ hϕ
  intro J S Y idx
  refine ⟨raw ∘ pick,?_,?_,U,hU,relabel_letter_bits_rates place raw U pick hrates,?_⟩
  · intro w
    have hw := hpoly (pick w)
    rw [hpick w] at hw
    exact hw
  · intro w σ
    have hw := hz (pick w) σ
    rw [hpick w] at hw
    exact hw
  · intro n' l' x digits len
    obtain ⟨v⟩ := words (n' := n') (l' := l') x
      (fun a j => (digits a j).map (Option.map pick))
      (fun a j => by simpa only [List.length_map] using len a j)
    exact relabel_word raw U pick digits v

end Q484.Main

