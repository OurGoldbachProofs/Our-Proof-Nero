import Q484.ChartFull.FixedGrid
import Q484.Main.CommonChart
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.ChartFull
open Q484.Scales Q484.PositiveSection Q484.Smooth Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

theorem chart_approximation {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (E : VectorExtension A)

    (projective : ProjectiveEmbedding A)
    (P : E.points) (hdense : DenseRange (fun a : ℤ =>
      pointSupport A.variety (a • E.project (fieldSource K) P).toMul))
    (fw : ∀ [Algebra K ℂ] {r : ℕ} (emb : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion emb]
      (i : Fin r) (q : poly K i →ₐ[K] Γ(A.variety.left,emb ⁻¹ᵁ U K i)), characterSection84 E emb i q) :
    ∃ (r : ℕ) (emb : A.variety.left ⟶ space (Fin r) K) (i : Fin r),
      IsClosedImmersion emb ∧ emb ≫ projection (Fin r) K = A.variety.hom ∧
      ∃ (hV : IsAffineOpen (emb ⁻¹ᵁ U K i)) (s : (emb ⁻¹ᵁ U K i).toScheme ⟶ E.total.left)
        (hs : s ≫ E.projection.left = (emb ⁻¹ᵁ U K i).ι)
        (q : poly K i →ₐ[K] Γ(A.variety.left,emb ⁻¹ᵁ U K i))
        (BIdx CIdx : ℕ) (p : Fin BIdx → Γ(A.variety.left,emb ⁻¹ᵁ U K i))
        (w : Fin CIdx → Γ(A.variety.left,emb ⁻¹ᵁ U K i)) (δ : Γ(A.variety.left,emb ⁻¹ᵁ U K i))
        (g : A.variety.left ⟶ space (Veronese.Coord (Fin r)) K),
      Function.Surjective q ∧ (∀ a, q a = emb.app (U K i) (chartEquiv K i a)) ∧
      IsClosedImmersion g ∧ g ≫ projection (Veronese.Coord (Fin r)) K = A.variety.hom ∧
      g ⁻¹ᵁ U K none = A.variety.left.basicOpen δ ∧
      Dense (A.variety.left.basicOpen δ : Set A.variety.left) ∧
      IsAffineOpen (E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ) ∧
      Function.Surjective (aeval (R := K) (totalCoords E hV
        δ s hs (localizedFamily δ p w))) ∧
      ∃ (a : ℤ) (hx : pointSupport E.total (a • P).toMul ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ),
    ∀ [Algebra K ℂ] {n : ℕ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (_ : complexExponential E exp) (_ : Function.Surjective exp)
    (_ : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (c : E.parameters (Fin n)) (good : chartGood c)

    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    {m aux : ℕ → ℕ} (h : PaperScale m aux) {k : ℕ} (hk : 0 < k)
    (l : ℕ) (A₀ : ℝ),
    let t := baseCoordinates ℂ c good
    let U := emb ⁻¹ᵁ U K i
    let hU := hV
    let coord := fun k => q (X k)
    let σ := Unit ⊕ (Option (Fin n) × ((Fin BIdx ⊕ Fin CIdx ⊕ Unit) ⊕ Fin E.degree))
    let C := receivingRegular E _ (totalCoords E hU δ s hs (localizedFamily δ p w)) hx
    ∀ᶠ b : ℕ in atTop, ∃ v w₀ : ℕ, ∀ T : ℝ, ∀ᶠ d : ℕ in atTop, ∀ᶠ j in atTop,
    let R := smoothR (m j)
    let rad := 1 / R^v
    let eta := (R^b)⁻¹
    let N := m j ^ k
    0 < N ∧ 0 < rad ∧ ∀ [NeZero N],
    ∃ (bits : ℕ) (bad : Finset (FullGrid (Fin n) N)),
      (bits:ℝ) ≤ (m j:ℝ)*R^(d+3) ∧
      (bad.card:ℝ) ≤ 2 * (Fintype.card (FullGrid (Fin n) N):ℝ) * R^(-A₀) ∧
    (∀ x, x ∉ bad ↔ outsideTubes (E := E) exp e t mark emb i g none (8*eta) x) ∧
    ∀ {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra K F] [Algebra K Ω]
      [Algebra F Ω] [IsScalarTower K F Ω] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
      (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
      (_ : Function.Injective label) (_ : ∀ y, N • y = 0 → ∃ v, label v = y)
      (_ : ∀ g : F ≃ₐ[K] F, g • (N • Q) = N • Q)
      (_ : towerPoints K Ω ℂ E.total (towerPoints K F Ω E.total Q) = exp ((N : ℂ)⁻¹ • mark))
      (_ : ∀ u, towerPoints K Ω ℂ E.total (towerPoints K F Ω E.total (label u)) =
        periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N u)
      (dir : Option (Fin n) → Fin n ↪ Fin l) (idx : Fin l),
    let ρ := (conjugateEmbedding K F Ω 1).toRingHom
    ∀ (im : F), ρ im = Complex.I →
    ∃ (coeff : FullGrid (Fin n) N → MvPolynomial σ F → (Fin l → ℕ) → F)
      (z : FullGrid (Fin n) N → (Fin l → ℂ) → σ → ℂ),
      (∀ x ∉ bad, chartKeep C Q label x) ∧
      (∀ x ∉ bad, ∀ a, (∀ k, ‖a k‖ = 1) → ∀ i, ‖z x a i‖ ≤ R^w₀) ∧
      (∀ x ∉ bad, ∀ a, (∀ k, ‖a k‖ = 1) →
        z x a (.inl ()) = (x.1.val : ℂ) / N + (rad : ℂ) * a idx) ∧
      (∀ x ∉ bad, ∀ a, (∀ k, ‖a k‖ = 1) → ∀ h,
        let y := exp (t.symm (gridLog e t mark x h)) + exp (t.symm (fun k => (rad : ℂ) * a (dir h k)))
        ∃ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ,
          4 * eta ≤ ‖frame coord (ambientEval U (y.toMul ≫ E.projection)
            (A.variety.left.basicOpen_le δ hy))‖ ∧
          ∀ i, z x a (.inr (h,i)) = ambientEval _ y.toMul hy
            (totalCoords E hU δ s hs (localizedFamily δ p w) i)) ∧
      (∀ x ∉ bad, ∀ P a, (∀ k, ‖a k‖ = 1) →
        HasSum (fun h => ρ (coeff x P h) * (rad : ℂ) ^ (∑ k, h k) * ∏ k, a k ^ h k)
          (eval (z x a) (MvPolynomial.map ρ P))) ∧
    ∀ {Λ : Type} (freq : Λ → Option (Fin n) → Fin n → ℤ) (a₀ : Λ → ℤ),
      (∀ u h k, ‖(freq u h k : ℂ)‖ ≤ m j) → (∀ u, ‖(a₀ u:ℂ)‖ ≤ m j) →
    ∃ (H : Λ → Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ) (shift : Λ → ℂ),
      (∀ u h a, H u h (periodMatrix e t *ᵥ a) =
        2 * Real.pi * Complex.I * ∑ k, (freq u h k : ℂ) * a k) ∧
      (∀ u, H u none (t mark) = 2 * Real.pi * Complex.I * a₀ u + shift u) ∧
    ∀ (J : ℕ), J ≤ jetOrder (m j) → ∀ S : Finset (Fin l → ℕ), (∀ k ∈ S, (∑ a, k a) ≤ J) →
    let target := fun u => stationJetCoeff
      (fun x : FullGrid (Fin n) N => Complex.exp
        (2 * Real.pi * Complex.I * (gridCharacterResidue (a₀ u) (freq u) x).val / N))
      (fun _ => fun k => characterDirection (H u) (shift u) idx (fun h => dir h) (Pi.single k 1))
    ∃ poly : Λ → MvPolynomial σ F, ∀ u, ((poly u).totalDegree:ℝ) ≤ (m j:ℝ)*R^(d+3) ∧
      (∀ a, ∃ l t : ℤ, (2 : F) ^ bits * (poly u).coeff a = (l : F) + (t : F) * im) ∧
      (∀ τ : F →+* ℂ, Real.log (1 + ∑ a ∈ (poly u).support, ‖τ ((poly u).coeff a)‖) ≤ (m j:ℝ)*R^(d+3)) ∧
      ∀ x ∉ bad,
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S (fun k => ρ (coeff x (poly u) k))) -
          Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S (target u x))‖ ≤
          (1/2 : ℝ)^⌈(m j:ℝ)*R^T⌉₊ := by


  obtain ⟨r,emb,i,hcl,he,hi,hV,s,hs,q,hq,happ,BIdx,CIdx,p,w,δ,hδ,hd,hb,hgen,
    haff,hall,g,hg,hg',hop,hne⟩ := Q484.Main.common_chart E projective
  obtain ⟨a,hx⟩ := receiving_multiple E P hdense (A.variety.left.basicOpen δ) (hop ▸ hne)
  refine ⟨r,emb,i,hcl,he,hV,s,hs,q,BIdx,CIdx,p,w,δ,g,hq,happ,hg,hg',hop,hd,haff,hall,a,hx,?_⟩
  intro _ n e exp hexp onto ker c good mark m aux h k hk l A₀
  exact fixed_grid E e exp hexp onto ker c good emb i he hi q happ s hs (fw emb i q)
    δ p w hb hx haff hall g none hop mark h hk l A₀

end Q484.ChartFull






#print axioms Q484.ChartFull.chart_approximation
