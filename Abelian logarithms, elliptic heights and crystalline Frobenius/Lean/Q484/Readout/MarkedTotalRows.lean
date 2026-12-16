import Q484.Readout.MarkedTotalChart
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
theorem markedTotalRows {K L Ω : Type} [Field K] [Field L] [Field Ω]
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
    (bad : Finset (FullGrid (Fin n) N)) {R W₀ W : ℝ} (hR : 0 < R) (hW : 2 ≤ W₀)
    (hw : W₀ * 2 ^ n ≤ W)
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
    let y := fun (x : FullGrid (Fin n) N) j w => exp (t.symm (gridLog e t u x j)) + exp (t.symm w)
    let τ := (conjugateEmbedding K L Ω 1).toRingHom
    (∀ x ∉ bad, ∀ j (w : Fin n → ℂ), ‖w‖ < R →
      ∃ h : (y x j w).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ,
        4 * eps ≤ ‖frame coord (ambientEval U ((y x j w).toMul ≫ E.projection)
          (A.variety.left.basicOpen_le δ h))‖) →
    (∀ x ∉ bad, ∀ j i, ‖sectionAt C (C.coord i) (y x j 0)‖ ≤ W₀) →
    (∀ x ∉ bad, rowHeight C Q label x τ * 2 ^ n ≤ W) ∧
    (∀ x ∉ bad, chartKeep C Q label x) ∧
    ∀ x ∉ bad,
    ∀ v : Fin d → ℂ, (∀ l, ‖v l‖ = 1) → ∀ j,
      let a := y x j (fun l => (r : ℂ) * v (idx j l))
      ∃ h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ,
        4 * eps ≤ ‖frame coord (ambientEval U (a.toMul ≫ E.projection)
          (A.variety.left.basicOpen_le δ h))‖ ∧
        ∀ i, z x τ v (.inr (j,i)) = ambientEval _ a.toMul h
          (totalCoords E hU δ s hs (localizedFamily δ p w) i) := by
  intro C ht t y τ hm hb
  have hw' : W₀ ≤ W := (le_mul_of_one_le_right (by linarith : 0 ≤ W₀)
    (show (1 : ℝ) ≤ 2 ^ n from one_le_pow₀ (by norm_num))).trans hw
  have hr' : r ≤ 1 / (2 * M₁ * W₀ ^ m₀) := by
    have h0 : 0 < W₀ := by linarith
    have h1 : 0 < M₁ := by linarith
    apply hrW.trans
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le hw' m₀) (by positivity))
  have step := fun (x : FullGrid (Fin n) N) (h : x ∉ bad) => markedTotalChart hU δ s hs coord eps p w hx c good
    e exp hexp ker u Q label hi ho hf hQ hl x hR hW hr hrR hM hr' idx z ht (hm x h) (hb x h)
  exact ⟨fun x h => (mul_le_mul_of_nonneg_right (step x h).2.1 (by positivity)).trans hw,
    fun x h => (step x h).1, fun x h => (step x h).2.2⟩

end Q484.Readout

