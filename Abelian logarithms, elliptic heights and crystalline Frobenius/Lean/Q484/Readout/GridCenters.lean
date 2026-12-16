import Q484.FourierCut.GoodGrid
import Q484.Readout.MarkedTotalChart

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Q484.Spread Q484.Arch Q484.TangentBase Q484.Projection Q484.Projection.ProjectiveChart
open Q484.Main Q484.Scales Q484.PositiveSection MvPolynomial
attribute [local instance] sectionAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

theorem gridCenters {K : Type} [Field K] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A}
    {Idx BIdx CIdx : Type} [Fintype Idx] [Fintype BIdx] [Fintype CIdx]
    {n m : ℕ} {base : fieldSource K ⟶ E.total}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hsurj : Function.Surjective exp)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (c : E.parameters (Fin n)) (good : chartGood c)
    (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (f : A.variety.left ⟶ space (Fin m) K) (i : Fin m)
    (q : poly K i →ₐ[K] Γ(A.variety.left, f ⁻¹ᵁ U K i))
    (hq : ∀ r, q r = f.app (U K i) (chartEquiv K i r))
    (hU : IsAffineOpen (f ⁻¹ᵁ U K i)) (δ : Γ(A.variety.left, f ⁻¹ᵁ U K i))
    (g : A.variety.left ⟶ space Idx K) (j : Idx)
    (hg : g ⁻¹ᵁ U K j = A.variety.left.basicOpen δ)
    (s : (f ⁻¹ᵁ U K i).toScheme ⟶ E.total.left) (hs : s ≫ E.projection.left = (f ⁻¹ᵁ U K i).ι)
    (p : BIdx → Γ(A.variety.left, f ⁻¹ᵁ U K i)) (w : CIdx → Γ(A.variety.left, f ⁻¹ᵁ U K i))
    (hx : pointSupport E.total base ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ)
    {M D : ℕ → ℕ} (h : PaperScale M D) {k : ℕ} (hk : 0 < k) :
    let C := receivingRegular E _ (totalCoords E hU δ s hs (localizedFamily δ p w)) hx
    let t := baseCoordinates ℂ c good
    ∃ (B T : ℝ) (r : ℕ), 1 ≤ B ∧ 1 ≤ T ∧ ∀ᶠ b : ℕ in atTop, ∀ᶠ l in atTop,
      let N := M l ^ k
      let eta := (smoothR (M l)^b)⁻¹
      0 < N ∧ 0 < eta ∧ 8 * eta ≤ 1 ∧ ∀ [NeZero N],
      ∃ bad : Finset (FullGrid (Fin n) N),
        bad.card * ⌊smoothR (M l)⌋₊ ^ 40 ≤ 2 * Fintype.card (FullGrid (Fin n) N) ∧
        ∀ x ∉ bad,
          let y := fun a v => exp (t.symm (gridLog e t u x a)) + exp (t.symm v)
          (∀ a (v : Fin n → ℂ), ‖v‖ < eta / T →
            ∃ hy : (y a v).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ,
              4 * eta ≤ ‖frame (fun l => q (X l))
                (ambientEval (f ⁻¹ᵁ U K i) ((y a v).toMul ≫ E.projection)
                  (A.variety.left.basicOpen_le δ hy))‖) ∧
          (∀ a z, ‖sectionAt C (C.coord z) (y a 0)‖ ≤ B * ((8 * eta) ^ r)⁻¹) := by
  intro C t
  have hne : A.variety.left.basicOpen δ ≠ ⊥ := by
    have hmem : E.projection.left (pointSupport E.total base) ∈ A.variety.left.basicOpen δ := hx
    intro he
    rw [he] at hmem
    exact hmem
  obtain ⟨B,T,r,hB,hT,hh⟩ := Q484.FourierCut.good_grid_frame hexp hsurj e t u
    f i q hq δ g j hg hne C le_rfl h hk
  refine ⟨B,T,r,hB,hT,?_⟩
  filter_upwards [hh] with b hb
  filter_upwards [hb] with l hl
  intro N eta
  obtain ⟨hn,heta,hle,hgood⟩ := hl
  refine ⟨hn,heta,hle,?_⟩
  intro inst
  obtain ⟨bad,hcard,hx'⟩ := hgood
  refine ⟨bad,hcard,?_⟩
  intro x hxb y
  exact ⟨fun a => (hx' x hxb a).2, fun a => (hx' x hxb a).1⟩

end Q484.Readout
