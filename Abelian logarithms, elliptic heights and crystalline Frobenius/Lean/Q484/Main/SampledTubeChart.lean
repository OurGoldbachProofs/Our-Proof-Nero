import Q484.Main.SampledTowerBound
import Q484.FourierCut.ChartKeepScale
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


/-- A single exceptional set for the coordinate chart works at every
complex conjugate. The finite-place estimate gives the required cardinality. -/
theorem sampled_tube_chart [IsAlgClosed L] (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (aux : ℕ → ℕ) (hscale : PaperScale m aux) (hk : 0 < k)
    (sample : towerSamplingBound (k := k) (m := m) (D := D) (Q := Q) (label := label)
      E eₚ v C B R₀ params good period exp mark aux) :
    let t := baseCoordinates ℂ params good
    ∀ᶠ j in atTop,
    let N := m j ^ k
    ∀ [NeZero N],
    ∃ chart : Finset (FullGrid (Fin n) N),
      chart.card * ⌊smoothR (m j)⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n) N) ∧
      (∀ x ∉ chart, chartKeep C (Q j) (label j) x) ∧
    ∀ (hi : Function.Injective (label j))
      (ho : ∀ y : fieldRows E.total (D j), N • y = 0 → ∃ x, label j x = y)
      (hf : ∀ g : D j ≃ₐ[K] D j, g • (N • Q j) = N • Q j),
      (∀ (g : D j ≃ₐ[K] D j) (x : FullGrid (Fin n) (m j ^ k)) (j₀ : Option (Fin n)) (z : Fin n → ℂ),
        restrictPoints E.total (embeddingArrow (conjugateEmbedding K (D j) Ω g))
          (gridBlock (Q j) (label j) x j₀) + exp (t.symm z) =
        exp (t.symm (gridLog period t mark (fullGridPerm (label j) hi ho (Q j) hf g x) j₀ + z))) := by
  intro t
  obtain ⟨cₚ,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,asymp⟩ := sample
  obtain ⟨b,run⟩ := asymp.exists
  obtain ⟨_,_,levels⟩ := run 0 0 le_rfl le_rfl
  filter_upwards [levels, Q484.FourierCut.chart_keep_scale hscale hk ((n+1)*(2*cₚ))] with j hlevel hsize
  intro N _
  obtain ⟨_,_,_,_,_,_,dat⟩ := hlevel
  obtain ⟨_,_,_,_,_,_,_,tube,recv⟩ := dat
  let σ : D j →ₐ[K] L := IsAlgClosed.lift
  obtain ⟨_,bad,hbad,_,_,hkeep⟩ := recv σ
  exact ⟨bad,hsize bad hbad,fun x hx => (hkeep x hx).choose,fun _ _ _ => tube⟩

end Q484.Main
