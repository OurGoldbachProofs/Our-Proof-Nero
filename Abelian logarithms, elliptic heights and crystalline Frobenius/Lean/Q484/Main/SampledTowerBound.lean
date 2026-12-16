import Q484.Main.SamplingDataBound
import Q484.Main.TowerInput
import Q484.Main.ReceivingSelection
import Q484.Scales.Paper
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


def towerSamplingBound (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (aux : ℕ → ℕ) : Prop :=
    let t := baseCoordinates ℂ params good
    ∃ cₚ : ℕ,
    ∃ (D₀ d : ℕ) (P Q₀ : ℝ) (u : (Fin E.degree → ℂ) →ₗ[ℂ] (Fin n → ℂ)),
    0 ≤ P ∧ 1 ≤ Q₀ ∧ (∀ v, exp (period (u v)) = E.ambientKernel ℂ v) ∧
    ∃ H : ℝ, 0 ≤ H ∧
    ∃ (a b₀ m₀ : ℕ) (M₁ : ℝ), 0 < b₀ ∧ 1 ≤ M₁ ∧
    ∃ (B₃ T₃ : ℝ) (r₃ : ℕ), 1 ≤ B₃ ∧ 1 ≤ T₃ ∧
    ∃ (c a₂ a₁ : ℕ) (C₀ C₁ : ℝ), 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ᶠ b : ℕ in atTop,
    let R := fun j => smoothR (m j)
    ∀ (α β : ℝ), 0 ≤ α → 0 ≤ β →
    let M₂ := fun j => ⌈precision α (m j) (aux j) * R j ^ β⌉₊
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ᶠ j in atTop,
    let N := m j ^ k
    let eta := (R j ^ b)⁻¹
    let W := R j ^ (b*r₃+1)
    let r := 1 / R j ^ ((b*r₃+1)*m₀+b+2)
    0 < r ∧ r ≤ 1 ∧ 1 ≤ W ∧ 0 < N ∧ 0 < eta ∧ 8 * eta ≤ 1 ∧ ∀ [NeZero N],
    ∃ bad : Finset (FullGrid (Fin n) N),
    bad.card * ⌊R j⌋₊ ^ 40 ≤ 2 * Fintype.card (FullGrid (Fin n) N) ∧
    letI : NumberField (D j) := towerNumberField K (D j)
    N • Q j = restrictPoints E.total (fieldPointArrow K (D j)) R₀ ∧
    ∃ (hi : Function.Injective (label j))
      (ho : ∀ y : fieldRows E.total (D j), N • y = 0 → ∃ x, label j x = y)
      (hf : ∀ g : D j ≃ₐ[K] D j, g • (N • Q j) = N • Q j),
      levelSamplingBound (Ω := Ω) C params good period mark D₀ d P Q₀ u H a b₀ m₀ M₁ c a₂ a₁ C₀ C₁
        C₂ (M₂ j) eta W r (Q j) (label j) hi ho hf bad ∧
      (∀ (g : D j ≃ₐ[K] D j) (x : FullGrid (Fin n) (m j ^ k)) (j₀ : Option (Fin n)) (z : Fin n → ℂ),
        restrictPoints E.total (embeddingArrow (conjugateEmbedding K (D j) Ω g))
          (gridBlock (Q j) (label j) x j₀) + exp (t.symm z) =
        exp (t.symm (gridLog period t mark (fullGridPerm (label j) hi ho (Q j) hf g x) j₀ + z))) ∧
      ∀ σ : D j →ₐ[K] L,
      ∃ (b : Fin n → ZMod (m j ^ k)) (bad : Finset (FullGrid (Fin n) (m j ^ k))),
        bad.card * (m j ^ k)^2 ≤ (n+1)*(2*cₚ) * Nat.card (FullGrid (Fin n) (m j ^ k)) ∧
        (∀ j₀ : ℕ, Function.Bijective (fun x => x + j₀ • b)) ∧
        (∀ (j₀ : ℕ) x, receivingPoints E σ (j₀ • Q j + label j x) =
          receivingPoints E σ (label j (x + j₀ • b)) + eₚ (((j₀ : L) / ((m j ^ k : ℕ) : L)) • v)) ∧
        ∀ x ∉ bad, ∃ hx : chartKeep C (Q j) (label j) x, ∀ j₀ a,
          ‖σ (sectionValue C.U (C.coord a) (gridBlock (Q j) (label j) x j₀).toMul.left (hx j₀))‖ ≤ B

/-- The division field, the finite-place exceptional sets and the complex
interpolants refer to the very same labels and marked point. -/
theorem sampled_towerBound (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    (model : sampledModelBound C params good R₀)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (period z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    {aux : ℕ → ℕ} (hscale : PaperScale m aux) (hk : 0 < k)
    (point : ∀ᶠ r in atTop, towerPoints K Ω ℂ E.total (towerPoints K (D r) Ω E.total (Q r)) =
      exp (((m r ^ k : ℕ) : ℂ)⁻¹ • mark))
    (labels : ∀ᶠ r in atTop, ∀ x, towerPoints K Ω ℂ E.total
      (towerPoints K (D r) Ω E.total (label r x)) =
      periodValue (exp.comp period.toLinearMap.toAddMonoidHom) (m r ^ k) x)
    (data : ∀ᶠ r in atTop,
        m r ^ k • towerPoints K (D r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) R₀ ∧
        Function.Injective (label r) ∧
        ∀ y : fieldRows E.total (D r), m r ^ k • y = 0 → ∃ x, label r x = y)
    (rows : receivingRows E eₚ v C.U C.coord B k m D Q label) :
    towerSamplingBound (k := k) (m := m) (D := D) (Q := Q) (label := label)
      E eₚ v C B R₀ params good period exp mark aux := by
  unfold towerSamplingBound
  intro t
  obtain ⟨cₚ,hp⟩ := tower_input E eₚ v C B R₀ period exp ker t mark point labels data rows
  obtain ⟨D₀,d,P,Q₀,u,hP,hQ₀,hu,H,hH,a,b₀,m₀,M₁,hb,hM,B₃,T₃,r₃,hB₃,hT₃,
    c,a₂,a₁,C₀,C₁,hC₀,hC₁,choose⟩ := model period exp hexp onto ker mark hscale hk
  refine ⟨cₚ,D₀,d,P,Q₀,u,hP,hQ₀,hu,H,hH,a,b₀,m₀,M₁,hb,hM,B₃,T₃,r₃,hB₃,hT₃,
    c,a₂,a₁,C₀,C₁,hC₀,hC₁,?_⟩
  filter_upwards [choose] with b hb'
  intro R α β hα hβ M₂
  obtain ⟨C₂,hC₂,run⟩ := hb' α β hα hβ
  refine ⟨C₂,hC₂,?_⟩
  filter_upwards [run,hp,point,labels] with j hj local₀ hjQ hjlab
  obtain ⟨hr,hr',hW,hN,hη,hη',levels⟩ := hj
  refine ⟨hr,hr',hW,hN,hη,hη',?_⟩
  intro hn
  letI : NumberField (D j) := towerNumberField K (D j)
  obtain ⟨bad,hbad,level⟩ := levels
  obtain ⟨div,hi,ho,hf,tube,recv⟩ := local₀
  exact ⟨bad,hbad,div,hi,ho,hf,level (Ω := Ω) (Q j) (label j) hi ho hf hjQ hjlab div,tube,recv⟩

end Q484.Main
