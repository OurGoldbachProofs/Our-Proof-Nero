import Q484.Readout.MarkedGridChart
import Q484.Geometry.ReceivingRegular
import Q484.Projection.TotalValues
import Q484.PositiveSection.Affine
import Q484.Readout.RowRadiusCost
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase

open Q484.Projection Q484.PositiveSection
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000 in
theorem markedTotalChart {K L Ω : Type} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {BIdx CIdx : Type} [Fintype BIdx] [Fintype CIdx]
    {n N : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    {U : A.variety.left.Opens} (hU : IsAffineOpen U) (δ : Γ(A.variety.left,U))
    (s : U.toScheme ⟶ E.total.left) (hs : s ≫ E.projection.left = U.ι)
    {I : Type} [Fintype I] (coord : I → Γ(A.variety.left,U)) (eps : ℝ)
    (p : BIdx → Γ(A.variety.left,U)) (w : CIdx → Γ(A.variety.left,U))
    (hx : pointSupport E.total base ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ)
    (c : E.parameters (Fin n)) (good : chartGood c)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (Q : fieldRows E.total L)
    (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (hi : Function.Injective label)
    (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
    (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
    (hQ : towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total Q) = exp ((N : ℂ)⁻¹ • u))
    (hl : ∀ v, towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total (label v)) =
      periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N v)
    (x : FullGrid (Fin n) N) {R W : ℝ} (hR : 0 < R) (hW : 2 ≤ W)
    {d m₀ : ℕ} {r M₁ : ℝ} (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M₁)
    (hrW : r ≤ 1 / (2 * M₁ * W ^ m₀))
    (idx : Option (Fin n) → Fin n ↪ Fin d)
    (z : FullGrid (Fin n) N → (L →+* ℂ) → (Fin d → ℂ) → Unit ⊕ (Option (Fin n) × ((BIdx ⊕ CIdx ⊕ Unit) ⊕ Fin E.degree)) → ℂ) :
    let C := receivingRegular E _ (totalCoords E hU δ s hs (localizedFamily δ p w)) hx
    (∀ x, chartKeep C Q label x → ∀ (ψ : L →+* ℂ) (v : Fin d → ℂ) j i w,
      (∀ l, ‖v l‖ = 1) →
      sectionTube C c good ψ (gridBlock Q label x j) (C.coord i)
        (fun l => (rowGridRadius C Q label x ψ r M₁ m₀ : ℂ) * v (idx j l)) w →
        z x ψ v (.inr (j,i)) = w) →
    let t := baseCoordinates ℂ c good
    let y := fun j w => exp (t.symm (gridLog e t u x j)) + exp (t.symm w)
    let τ := (conjugateEmbedding K L Ω 1).toRingHom
    (∀ j (w : Fin n → ℂ), ‖w‖ < R →
      ∃ h : (y j w).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ,
        4 * eps ≤ ‖frame coord (ambientEval U ((y j w).toMul ≫ E.projection)
          (A.variety.left.basicOpen_le δ h))‖) →
    (∀ j i, ‖sectionAt C (C.coord i) (y j 0)‖ ≤ W) →
    chartKeep C Q label x ∧ rowHeight C Q label x τ ≤ W ∧
    ∀ v : Fin d → ℂ, (∀ l, ‖v l‖ = 1) → ∀ j,
      let a := y j (fun l => (r : ℂ) * v (idx j l))
      ∃ h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ,
        4 * eps ≤ ‖frame coord (ambientEval U (a.toMul ≫ E.projection)
          (A.variety.left.basicOpen_le δ h))‖ ∧
        ∀ i, z x τ v (.inr (j,i)) = ambientEval _ a.toMul h
          (totalCoords E hU δ s hs (localizedFamily δ p w) i) := by
  intro C ht t y τ hm hb
  obtain ⟨keep,height,he⟩ := markedGridChart C c good e exp hexp ker u Q label hi ho hf
    hQ hl x hR hW hr hrR hM hrW idx z ht (fun j v h => (hm j v h).choose) hb
  refine ⟨keep,height,?_⟩
  intro v hv j a
  have hn : ‖fun l => (r : ℂ) * v (idx j l)‖ < R := by
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hr.le).mpr ?_) hrR
    intro l
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, hv, mul_one, le_refl]
  obtain ⟨ha,hframe⟩ := hm j _ hn
  refine ⟨ha,hframe,fun i => (he v hv j i).trans ?_⟩
  change sectionAt C (C.coord i) a = sectionValue C.U (C.coord i) a.toMul.left ha
  rw [sectionAt, dif_pos ha]

end Q484.Readout

