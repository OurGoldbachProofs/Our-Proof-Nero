import Q484.Main.PolynomialRow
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


/-- The polynomial realizing this particular matrix, with its coefficient
bound before any choice of the Fourier accuracy. -/
def polynomialRowBits {K L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field L] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {ρ : Type} [Fintype ρ] {x₀ : fieldSource K ⟶ E.total}
    (C : RegularChart E.total x₀ ρ) (params : E.parameters (Fin n)) (good : chartGood params)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    {l : ℕ} (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l)
    {S : Finset (Fin l → ℕ)} {Y : Type} (idx : Y ≃ FullGrid (Fin n) N × ↥S)
    (M bitsMax D₀ d : ℕ) (Q₀ : ℝ) (im : K) (r₀ : ℝ) (raw : Matrix Y Y L) : Prop :=
    let D := ((n+1) * (D₀ + d + 2) + 2) * (M + 1)
    let B := Real.exp (((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) * M)
    ∃ (bits : ℕ) (rad : FullGrid (Fin n) N → (L →+* ℂ) → ℝ), bits ≤ bitsMax ∧ (∀ x ψ, 0 < rad x ψ) ∧
    ∃ z : FullGrid (Fin n) N → (L →+* ℂ) → (Fin l → ℂ) → Unit ⊕ (Option (Fin n) × ρ) → ℂ,
      gridDirections (E := E) C params good Q label e rad z ∧
      (∀ x ψ v, (∀ j, ‖v j‖ = 1) → ∀ l, ‖z x ψ v l‖ ≤ rowHeight C Q label x ψ * 2 ^ n) ∧
      (∀ x, chartKeep C Q label x → ∀ ψ v, (∀ l, ‖v l‖ = 1) →
        z x ψ v (.inl ()) = (x.1.val : ℂ) / N + (rad x ψ : ℂ) * v i) ∧
      (∀ x, chartKeep C Q label x → ∀ (ψ : L →+* ℂ) (v : Fin l → ℂ) j u w, (∀ l, ‖v l‖ = 1) →
        sectionTube C params good ψ (gridBlock Q label x j) (C.coord u)
          (fun l => (rad x ψ : ℂ) * v (e j l)) w → z x ψ v (.inr (j,u)) = w) ∧
      jetPresentationBound S idx 1 (algebraMap K L im) bits D rad z raw
        (B * Real.exp r₀ + 2 / (2 : ℝ) ^ bits)


theorem polynomialRowBits.forget {K L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field L] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {ρ : Type} [Fintype ρ] {x₀ : fieldSource K ⟶ E.total}
    {C : RegularChart E.total x₀ ρ} {params : E.parameters (Fin n)} {good : chartGood params}
    {Q : fieldRows E.total L} {label : (Fin n → ZMod N) →+ fieldRows E.total L}
    {l : ℕ} {i : Fin l} {e : Option (Fin n) → Fin n ↪ Fin l}
    {S : Finset (Fin l → ℕ)} {Y : Type} {idx : Y ≃ FullGrid (Fin n) N × ↥S}
    {M bitsMax D₀ d : ℕ} {Q₀ : ℝ} {im : K} {r₀ : ℝ} {raw : Matrix Y Y L}
    (h : polynomialRowBits C params good Q label i e idx M bitsMax D₀ d Q₀ im r₀ raw) :
    polynomialRow C params good Q label i e idx M D₀ d Q₀ im r₀ raw := by
  obtain ⟨bits,rad,_,hr⟩ := h
  exact ⟨bits,rad,hr⟩

end Q484.Main
