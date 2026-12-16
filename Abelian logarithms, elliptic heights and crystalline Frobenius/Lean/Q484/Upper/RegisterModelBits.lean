import Q484.Local.RegisterPhysicalStageBits
import Q484.Upper.RegisterModelJet
import Q484.Main.RegisterBoxes
import Q484.Main.RegisterWitness
import Q484.Local.RegisterPhysicalResultJet
import Q484.Local.RegisterBoxStageBits
import Q484.Local.RegisterPhysicalJet
import Q484.PositiveSection.RegisterPhysicalDirect
import Q484.Local.RegisterPhysicalRates
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.PositiveSection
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

def registerModelDataBits (im : K) (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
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
        (∀ w, polynomialRowBits C params good (Q j) (label j) (h.symm (.inl ())) (shiftBlock h)
          order M (((n+1)*(D₀+d+2)+2)*(M+1)*(Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) + w₀ * ⌈Real.logb 2 R⌉₊) + 1 + M/2 + 1) D₀ d Q₀ im ‖shiftDelta (shiftBasisDelta h period t mark) (freq w)‖ (raw w)) ∧
        registerModelJet (m₀ := m j) (k := k) (label j) hinj ho (Q j) hfix period t mark p place
          d₀ g cc (aux j) (fun _ => D₁) idx coord active S τ ζ side P Wmax ψ raw


theorem registerModelBits (im : K) (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (aux : ℕ → ℕ) (α : ℝ)
    (hscale : PaperScale m aux) (hk : 2 ≤ k)
    (boxes : registerBoxBits (k := k) (m := m) (D := D) (Q := Q) (label := label) E C im p place R₀ params good period mark aux α) :
    registerModelDataBits (k := k) (m := m) (D := D) (Q := Q) (label := label) E C im p place R₀ params good period mark aux α := by
  have baseData := registerPhysicalStageBits (k := k) (m := m) (D := D) (Q := Q) (label := label)
    E C im p place R₀ params good period mark aux α hscale hk boxes
  unfold registerModelDataBits
  intro t g l h
  obtain ⟨D₁,hDM,cc,d₀,D₀,d,w₀,Q₀,hd,hQ₀,run⟩ := baseData
  refine ⟨D₁,hDM,cc,d₀,D₀,d,w₀,Q₀,hd,hQ₀,?_⟩
  filter_upwards [run] with b₀ hb₀
  intro T hT s C₀ hC₀
  filter_upwards [hb₀ T hT C₀ hC₀] with j dat
  intro R N P Wmax side β
  obtain ⟨hN,dat⟩ := dat
  refine ⟨hN,?_⟩
  intro nz ne
  letI : NumberField (D j) := towerNumberField K (D j)
  obtain ⟨bad,hbad,hQ,hinj,ho,hfix,ζ,hζ,hτ,letters⟩ := dat
  refine ⟨bad,hbad,hQ,hinj,ho,hfix,?_⟩
  intro τ ψ
  refine ⟨ζ,hζ,hτ,?_⟩
  intro I r m₁ idx coord active S hm₁
  obtain ⟨raw,hpoly,result⟩ := letters idx coord active S hm₁
  refine ⟨raw,hpoly,?_⟩
  exact registerModelOfJet (m₀ := m j) (k := k) (label j) hinj ho (Q j) hfix period t mark p place
    d₀ g cc (aux j) (fun _ => D₁) idx coord active S τ ζ side P Wmax ψ raw hζ.pow_eq_one result

end Q484.PositiveSection
#print axioms Q484.PositiveSection.registerModelBits
