import Q484.Upper.RegisterCorrectionBits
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

theorem sameFrequency {A B : Type} (freq : A → B) :
    ∃ pick : A → A, (∀ w, freq (pick w) = freq w) ∧
      ∀ w v, freq w = freq v → pick w = pick v := by
  let choose := fun b : Set.range freq => Classical.choose b.property
  refine ⟨fun w => choose ⟨freq w,w,rfl⟩,fun w => Classical.choose_spec
    (show freq w ∈ Set.range freq from ⟨w,rfl⟩),?_⟩
  intro w v h
  exact congrArg choose (Subtype.ext h)

def canonicalData (im : K) (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (aux : ℕ → ℕ) (α : ℝ) : Prop :=
    let t := baseCoordinates ℂ params good
    let g := Module.finrank K (lieSpace A.variety A.origin)
    let l := Fintype.card (Fin 1 × Letter (Fin n))
    let h := flattenShift n
    ∃ D₁ : Matrix (Fin l) (Fin l) ℂ, D₁ * shiftBasisMatrix h period t mark = 1 ∧
    ∃ (cc d₀ D₀ d w₀ : ℕ) (Q₀ : ℝ), k+75 ≤ d₀ ∧ 1 ≤ Q₀ ∧
    ∀ᶠ b₀ : ℕ in atTop, ∀ T : ℝ, 0 ≤ T →
    let s := ((d₀+6:ℕ):ℝ)+1+T+(k:ℝ)+70+((b₀:ℝ)+1)+1
    ∀ C₀ : ℝ, s+20 ≤ C₀ → ∀ᶠ j in atTop,
    let R := smoothR (m j)
    let N := m j ^ k
    let P := precision α (m j) (aux j)
    let Wmax := (2:ℝ)^((m j:ℝ)*R^((d₀+10:ℕ):ℝ))
    let side := ⌊(m j:ℝ)*(aux j:ℝ)^(2*α)*R^C₀⌋₊
    let β := Fin ⌈X (m j)^3⌉₊
    0 < N ∧ ∀ [NeZero N] [Nonempty β],
    letI : NumberField (D j) := towerNumberField K (D j)
    ∃ bad : Finset (FullGrid (Fin n) N),
    bad.card * ⌊R⌋₊ ^ 40 ≤ 2 * Fintype.card (FullGrid (Fin n) N) ∧
    N • Q j = restrictPoints E.total (fieldPointArrow K (D j)) R₀ ∧
    ∃ (hinj : Function.Injective (label j))
      (ho : ∀ y : fieldRows E.total (D j), N • y = 0 → ∃ x, label j x = y)
      (hfix : ∀ σ : D j ≃ₐ[K] D j, σ • (N • Q j) = N • Q j),
      let τ := (conjugateEmbedding K (D j) Ω 1).toRingHom
      let ψ := fun σ => (conjugateEmbedding K (D j) Ω σ).toRingHom
      ∃ ζ : D j, IsPrimitiveRoot ζ N ∧ τ ζ = Complex.exp (2 * Real.pi * Complex.I / N) ∧
      ∀ {I : Type} {r m₁ : ℕ} (idx : Fin r ≃ Fin k × β × Fin l)
        (coord : Fin m₁ ≃ ↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin l))ᶜ)) (Fin k → β)) × (Fin k → Letter (Fin n)))
        (active : I → Fin m₁) (S : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod N)), 0 < m₁ →
        let slot := fun a => activeEmbedding idx (targetGridKey (targetWord k h) coord (active a))
        let M := ⌈precision 0 (m j) (aux j) * R ^ ((d₀+1:ℕ):ℝ)⌉₊
        let J := m j * ⌈R⌉₊^(k+65)
        let Ξ := I × ((Fin k → ℤ) ⊕ Finset (Fin k))
        let b := towerShift slot (m j)
        let Λ := Ξ × (Fin k × β)
        let freq := fun (w : Λ) (i : Fin l) => -b w.1 (idx.symm (w.2.1,w.2.2,i))
        let Y := JetIndex l J × FullGrid (Fin n) N
        let order := globalJetOrder (FullGrid (Fin n) N) l J
        ∃ raw : Λ → Matrix Y Y (D j),
        (∀ w v, freq w = freq v → raw w = raw v) ∧
        (∀ w, polynomialRowBits C params good (Q j) (label j) (h.symm (.inl ())) (shiftBlock h)
          order M (((n+1)*(D₀+d+2)+2)*(M+1)*(Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) + w₀ * ⌈Real.logb 2 R⌉₊) + 1 + M/2 + 1) D₀ d Q₀ im ‖shiftDelta (shiftBasisDelta h period t mark) (freq w)‖ (raw w)) ∧
        registerCorrectionJet (m₀ := m j) (k := k) (label j) hinj ho (Q j) hfix period t mark p place
          d₀ g cc (aux j) (fun _ => D₁) idx coord active S τ ζ side P Wmax ψ raw

theorem canonicalRows [IsAlgClosed Ω] (im : K) (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (aux : ℕ → ℕ) (α : ℝ)
    (hscale : PaperScale m aux) (hk : 2 ≤ k)
    (hα : 0 < α)
    (roots : ∀ᶠ j in atTop, ∀ z : Ω, z ^ (m j ^ k) = 1 → z ∈ D j)
    (wit : registerWitnessBits (k := k) (m := m) (D := D) (Q := Q) (label := label) E C im p place R₀ params good period exp mark aux α) :
    canonicalData (k := k) (m := m) (D := D) (Q := Q) (label := label) E C im p place R₀ params good period mark aux α := by
  unfold canonicalData
  intro t g l h
  obtain ⟨D₁,B₁,hB,hDM,hM,hD⟩ := registerPhysicalConstants period t mark
  obtain ⟨cc,d₀,D₀,d,w₀,Q₀,hd,hQ₀,run⟩ := wit
  let dir := symbolDirections (shiftBasisMatrix h period t mark)
  have hK := (fourierRowBound_spec dir).1.le
  refine ⟨D₁,hDM,cc,d₀,D₀,d,w₀,Q₀,hd,hQ₀,?_⟩
  have hl : 0 < l := Fintype.card_pos
  filter_upwards [run] with b₀ hb₀
  intro T hT s C₀ hC₀
  filter_upwards [hb₀ T hT,boxNumerics hscale hk hα hK l d₀ hd hT s C₀ hC₀,roots,
    registerPhysicalDirect hscale (show 0 < k by omega) d₀ g cc n (by omega),
    registerPhysicalRates hscale (show 0 < k by omega) d₀ g n (by omega),
    eventually_physicalInput hscale hk hl hd hB,
    hscale.m_top.eventually (registerPhysicalBound l (show 4 < d₀ by omega) hB),
    (smooth_top.comp hscale.m_top).eventually (eventually_ge_atTop 1),
    hscale.m_top.eventually (eventually_ge_atTop 1)] with j dat budget hroot hword hrate hp hbound hR hm
  intro R N P Wmax side β
  obtain ⟨hN,dat⟩ := dat
  refine ⟨hN,?_⟩
  intro nz ne
  letI : NumberField (D j) := towerNumberField K (D j)
  obtain ⟨bad,cut,chart,region,eta,hcut,hcard,hkeep,hsep,_,_,hL₂,_,hbad,hQ,hinj,ho,hfix,letters⟩ := dat
  obtain ⟨ζ,hζ,hζ₀,_⟩ := levelRoot (D j) N hroot
  refine ⟨bad,hbad,hQ,hinj,ho,hfix,?_⟩
  intro τ ψ
  have hτ : τ ζ = Complex.exp (2 * Real.pi * Complex.I / N) := hζ₀
  refine ⟨ζ,hζ,hτ,?_⟩
  intro I r m₁ idx coord active S hm₁ slot M J Ξ b Λ freq Y order
  obtain ⟨raw,hpoly,hz,hphys,U₀,hU,hrates,hwords⟩ := letters idx b (shift_register_bound slot (m j))
  have hdec : (fun a b : Y => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq Y) :=
    Subsingleton.elim _ _
  rw [hdec] at hU hrates hwords
  obtain ⟨pick,hfreq,hsame⟩ := sameFrequency freq
  have hJ : 0 < m j * ⌈R⌉₊^(k+65) :=
    Nat.mul_pos hm (pow_pos (Nat.ceil_pos.mpr (zero_lt_one.trans_le hR)) _)
  refine ⟨raw ∘ pick,fun w v hv => congrArg raw (hsame w v hv),?_,?_⟩
  · intro w
    rw [← hfreq w]
    exact hpoly (pick w)
  refine registerCorrectionOfJet (m₀ := m j) (k := k) (label j) hinj ho (Q j) hfix period t mark p place
    (fun _ => D₁) (fun _ => hDM) hM (fun _ => hD) hword hrate hp hbound idx coord active S τ ζ side P Wmax ψ
    hζ.pow_eq_one hτ hm₁ hR bad.card hbad hJ (raw ∘ pick) U₀ ?_ ?_ hU
    (relabel_letter_bits_rates place raw U₀ pick hrates) ?_
  · exact boxAtStage (label j) hinj ho (Q j) hfix period t mark (m j) (jetOrder (m j)) S τ ζ
      hζ.pow_eq_one hτ idx slot J side R P Wmax ψ (raw ∘ pick) ⌈P*R^s⌉₊
      ⌈precision 0 (m j) (aux j)*R^((d₀+6:ℕ):ℝ)⌉₊ ⌈P*R^(((d₀+6:ℕ):ℝ)+1+T+(k:ℝ)+70)⌉₊
      budget hL₂ cut chart (chartKeep C (Q j) (label j)) hcut hcard hkeep hsep
      (gridGenerators (E := E) exp period t mark C) (fun σ w => hz σ (pick w))
  · intro w σ
    obtain ⟨M₀,E₀,he,hr,he'⟩ := hphys (pick w) σ
    refine ⟨M₀,E₀,he.trans ?_,hr,he'⟩
    exact congrArg (fun f => shiftedJet (jetIndices l J) order 1
      (fun x => physicalJet (N := N) h period t mark f
        (fullGridPerm (label j) hinj ho (Q j) hfix σ x)) + M₀ + E₀) (hfreq w)
  · intro n' l' x digits len
    obtain ⟨v⟩ := hwords (n' := n') (l' := l') x
      (fun a j => (digits a j).map (Option.map pick))
      (fun a j => by simpa only [List.length_map] using len a j)
    exact relabel_word raw U₀ pick digits v

theorem unboundedRow {I β X : Type} {r l m₀ : ℕ}
    (slot : I → Fin k ↪ Fin r) (idx : Fin r ≃ Fin k × β × Fin l)
    (raw : (I × ((Fin k → ℤ) ⊕ Finset (Fin k))) × (Fin k × β) → X)
    (hsame : ∀ w v, (fun i => -towerShift slot m₀ w.1 (idx.symm (w.2.1,w.2.2,i))) =
      (fun i => -towerShift slot m₀ v.1 (idx.symm (v.2.1,v.2.2,i))) → raw w = raw v)
    (a a' : I) (d : Fin k → ℤ) (s : Finset (Fin k)) (u v : Fin k × β)
    (hd : ¬boundedLetter m₀ (Sum.inl d)) :
    raw ((a,.inl d),u) = raw ((a',.inr s),v) := by
  apply hsame
  funext i
  have ht : boundedLetter m₀ (Sum.inr s) := trivial
  simp only [towerShift, if_neg hd, if_pos ht, towerLetter]
  rfl

#print axioms canonicalRows
#print axioms unboundedRow
end Q484.ChartPhysical
