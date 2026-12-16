import Q484.FourierCut.AffineCover
import Q484.FourierCut.AffineAnalytic

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.FourierCut
open Q484.Geometry Q484.Readout Q484.Arch Q484.TangentBase Metric
set_option maxHeartbeats 3200000

theorem exponential_cover_generators
    {F : Type} [Field F] [Algebra F ℂ] {A : AbelianVariety F}
    {E : VectorExtension A} {n d p : ℕ} {σ : Type} [Fintype σ]
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hx : complexExponential E exp)
    (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (b : fieldRows E.total ℂ) (M : (Fin d → ℂ) →L[ℂ] (Fin n → ℂ))
    (K : Fin p → Set (Fin d → ℂ)) (hk : ∀ i, IsCompact (K i))
    (hcover : complexCube d ⊆ ⋃ i, K i)
    (δ : Fin p → ℝ) (hδ : ∀ i, 0 < δ i)
    (T : Fin p → Over (Spec (.of F))) [∀ i, IsAffine (T i).left]
    (j : ∀ i, T i ⟶ E.total) [∀ i, IsOpenImmersion (j i).left]
    (lift : ∀ i, (Fin d → ℂ) → (Over.mk (fieldSpecMap F ℂ) ⟶ T i))
    (hm : ∀ i, ∀ y ∈ cthickening (δ i) (K i),
      (b + exp (u.symm (M y))).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ (j i).left ''ᵁ ⊤)
    (hp : ∀ i y, (b + exp (u.symm (M y))).toMul.left (⊥ : PrimeSpectrum ℂ) ∈
      (j i).left ''ᵁ ⊤ → lift i y ≫ j i = (b + exp (u.symm (M y))).toMul)
    (h : ∀ i, Γ((T i).left, ⊤)) (t : ∀ i, σ → Γ((T i).left.basicOpen (h i), ⊤))
    (f : (Fin d → ℂ) → σ → ℂ)
    (he : ∀ i, ∀ y ∈ cthickening (δ i) (K i), affineExpEval (T i) (lift i) y (h i) ≠ 0 →
      ∀ l, f y l = affineBasicEval (h i) (t i) (affineExpEval (T i) (lift i)) y l) :
    ∃ (C : ℝ) (R : ℕ), 1 ≤ C ∧ ∀ (ε margin : ℝ), 0 < ε → 0 < margin → margin ≤ 1 →
      0 < margin / (2 * C) ∧ 1 ≤ C * (margin ^ R)⁻¹ ∧
      generatorBalls f (siteDomain ε (localPole K
        (fun i y => affineExpEval (T i) (lift i) y (h i)) margin))
        margin (margin / (2 * C)) (C * (margin ^ R)⁻¹) := by
  refine affine_cover_generators K hk hcover δ hδ (fun i => (T i).left) h t
    (fun i => affineExpEval (T i) (lift i))
    (fun i => affineExpEval_analytic hx u b M (j i) (lift i) (hm i) (hp i)) f ?_
  intro i y hy hn
  have hu := isUnit_iff_ne_zero.mpr hn
  refine ⟨IsLocalization.Away.lift (h i) hu, fun s => ?_, fun l => ?_⟩
  · exact IsLocalization.Away.lift_eq (S := Γ((T i).left.basicOpen (h i), ⊤)) (h i) hu s
  · rw [he i y hy hn l]
    simp only [affineBasicEval, dite_eq_left hn]

theorem exists_exponential_cover_generators
    {F : Type} [Field F] [Algebra F ℂ] {A : AbelianVariety F}
    {E : VectorExtension A} {n d p : ℕ} {σ : Type} [Fintype σ]
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hx : complexExponential E exp)
    (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (b : fieldRows E.total ℂ) (M : (Fin d → ℂ) →L[ℂ] (Fin n → ℂ))
    (K : Fin p → Set (Fin d → ℂ)) (hk : ∀ i, IsCompact (K i))
    (hcover : complexCube d ⊆ ⋃ i, K i)
    (δ : Fin p → ℝ) (hδ : ∀ i, 0 < δ i)
    (T : Fin p → Over (Spec (.of F))) [∀ i, IsAffine (T i).left]
    (j : ∀ i, T i ⟶ E.total) [∀ i, IsOpenImmersion (j i).left]
    (hm : ∀ i, ∀ y ∈ cthickening (δ i) (K i),
      (b + exp (u.symm (M y))).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ (j i).left ''ᵁ ⊤)
    (h : ∀ i, Γ((T i).left, ⊤)) (t : ∀ i, σ → Γ((T i).left.basicOpen (h i), ⊤))
    (f : (Fin d → ℂ) → σ → ℂ)
    (hs : ∀ i, (cthickening (δ i) (K i)).Nonempty)
    (he : ∀ i, ∀ y ∈ cthickening (δ i) (K i),
      ∀ w : Over.mk (fieldSpecMap F ℂ) ⟶ T i, w ≫ j i = (b + exp (u.symm (M y))).toMul →
      affineExpEval (T i) (fun _ : Fin d → ℂ => w) y (h i) ≠ 0 →
      ∀ l, f y l = affineBasicEval (h i) (t i)
        (affineExpEval (T i) (fun _ : Fin d → ℂ => w)) y l) :
    ∃ lift : ∀ i, (Fin d → ℂ) → (Over.mk (fieldSpecMap F ℂ) ⟶ T i),
      (∀ i y, (b + exp (u.symm (M y))).toMul.left (⊥ : PrimeSpectrum ℂ) ∈
        (j i).left ''ᵁ ⊤ → lift i y ≫ j i = (b + exp (u.symm (M y))).toMul) ∧
    ∃ (C : ℝ) (R : ℕ), 1 ≤ C ∧ ∀ (ε margin : ℝ), 0 < ε → 0 < margin → margin ≤ 1 →
      0 < margin / (2 * C) ∧ 1 ≤ C * (margin ^ R)⁻¹ ∧
      generatorBalls f (siteDomain ε (localPole K
        (fun i y => affineExpEval (T i) (lift i) y (h i)) margin))
        margin (margin / (2 * C)) (C * (margin ^ R)⁻¹) := by
  choose lift hp _ using fun i => exists_affineExpEval hx u b M (j i) (hs i) (hm i)
  refine ⟨lift, hp, exponential_cover_generators hx u b M K hk hcover δ hδ T j lift hm hp h t f ?_⟩
  intro i y hy hn l
  exact he i y hy (lift i y) (hp i y (hm i y hy)) hn l

end Q484.FourierCut
