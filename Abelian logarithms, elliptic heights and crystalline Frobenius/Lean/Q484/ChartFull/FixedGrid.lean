import Q484.ChartFull.Projective
import Q484.ChartFull.RealCount
import Q484.ChartFull.Frequency
import Q484.ChartFull.RoundSeries
import Q484.ChartFull.TubeCenters
import Q484.Readout.MarkedTotalRows
import Q484.Readout.LetterRadius
import Q484.Readout.GridCenters
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.ChartFull
open Q484.Scales Q484.PositiveSection Q484.Smooth Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

theorem fixed_grid {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {n r : ℕ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (c : E.parameters (Fin n)) (good : chartGood c)
    (emb : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion emb] (i : Fin r)
    (he : emb ≫ projection (Fin r) K = A.variety.hom)
    (hi : pointSupport A.variety A.origin ∈ emb ⁻¹ᵁ U K i)
    (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i))
    (hq : ∀ a, q a = emb.app (U K i) (chartEquiv K i a))
    (s : (emb ⁻¹ᵁ U K i).toScheme ⟶ E.total.left)
    (hs : s ≫ E.projection.left = (emb ⁻¹ᵁ U K i).ι)
    (externalFW : characterSection84 E emb i q)
    {BIdx CIdx : Type} (δ : Γ(A.variety.left, emb ⁻¹ᵁ U K i))
    (p : BIdx → Γ(A.variety.left, emb ⁻¹ᵁ U K i))
    (w : CIdx → Γ(A.variety.left, emb ⁻¹ᵁ U K i))
    (hb : SectionBounds K (fun k => q (X k)) p w δ)
    [Fintype BIdx] [Fintype CIdx]
    {base : fieldSource K ⟶ E.total}
    (hx : pointSupport E.total base ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ)
    (haff : IsAffineOpen (E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ))
    (hgen : Function.Surjective (MvPolynomial.aeval (R := K)
      (totalCoords E ((affine_U K i).preimage emb) δ s hs (localizedFamily δ p w))))
    {Idx : Type} [Fintype Idx] (g : A.variety.left ⟶ space Idx K) (i₀ : Idx)
    (hg : g ⁻¹ᵁ U K i₀ = A.variety.left.basicOpen δ)
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    {m aux : ℕ → ℕ} (h : PaperScale m aux) {k : ℕ} (hk : 0 < k)
    (l : ℕ) (A₀ : ℝ) :
    let t := baseCoordinates ℂ c good
    let U := emb ⁻¹ᵁ U K i
    let hU := (affine_U K i).preimage emb
    let coord := fun k => q (X k)
    let σ := Unit ⊕ (Option (Fin n) × ((BIdx ⊕ CIdx ⊕ Unit) ⊕ Fin E.degree))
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
    (∀ x, x ∉ bad ↔ outsideTubes (E := E) exp e t mark emb i g i₀ (8*eta) x) ∧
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

  intro t U hU coord σ C
  obtain ⟨L,hL,hfreq⟩ := all_frequencies e t mark
  have happ := projective_interior E e exp hexp onto ker t emb i he hi q hq s hs externalFW
    δ p w hb h l hL
  obtain ⟨B,T₀,r₀,hB,hT,hcenters⟩ := gridCentersPower hexp onto e c good mark
    emb i q hq hU δ g i₀ hg s hs p w hx h hk (2 * ⌈A₀⌉₊)
  obtain ⟨a,b₀,m₀,M₁,hb₀,hM,hgrid⟩ :=
    gridSeries C haff c good (receivingRegular_gen E _ _ hx hgen)
  filter_upwards [happ,hcenters] with b happ' hcenter
  let w₀ := b*r₀+1
  let v := w₀*m₀+b+2
  refine ⟨v,w₀,?_⟩
  intro T
  filter_upwards [happ' v w₀ T] with d hd
  filter_upwards [hd,hcenter,(smooth_top.comp h.m_top).eventually (eventually_ge_atTop 4),letterRadius b m₀ r₀ n hB hT hM (smooth_top.comp h.m_top)] with j hj hc hr4 hr
  intro R rad eta N
  obtain ⟨hr₀,hr₁,hW,hrW,hrr,hWW⟩ := hr
  obtain ⟨hn,heta,_,hrows⟩ := hc
  obtain ⟨bits,hbits,happrox⟩ := hj
  refine ⟨hn,hr₀,?_⟩
  intro inst
  obtain ⟨bad,hcard,houtside,hgood⟩ := hrows
  refine ⟨bits,bad,hbits,real_bad_count hr4 A₀ hcard,houtside,?_⟩
  intro F Ω _ _ _ _ _ _ _ _ _ Q label hinj ho hf hQ hl dir idx ρ im him
  let radius := fun x ψ => rowGridRadius C Q label x ψ rad M₁ m₀
  obtain ⟨z,hdir,hz,h0,ht,coeff,hcoeff⟩ := hgrid Q label hinj ho hf idx dir radius
    (fun x ψ => rowGridRadius_pos C Q label x ψ rad M₁ m₀ hr₀ hM)
    (fun x ψ => rowGridRadius_le_one C Q label x ψ rad M₁ m₀ hr₁)
    (fun x ψ => rowGridRadius_le_inv C Q label x ψ rad M₁ m₀)
  obtain ⟨hw,hkeep,hy⟩ := markedTotalRows hU δ s hs coord eta p w hx c good e exp hexp ker mark
    Q label hinj ho hf hQ hl bad (div_pos heta (zero_lt_one.trans_le hT))
    (le_max_left _ _) hWW hr₀ hrr hM hrW dir z ht
    (fun x h => (hgood x h).1)
    (fun x h a k => ((hgood x h).2 a k).trans (le_max_right _ _))
  have hrq (x) (hxb : x ∉ bad) : radius x ρ = rad :=
    rowGridRadius_eq_of_le C Q label x ρ rad M₁ m₀ hM
      ((le_mul_of_one_le_right (by linarith [two_le_rowHeight C Q label x ρ])
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans (hw x hxb)) hrW
  have hcoord := fun x (hxb : x ∉ bad) a ha k => (hz x ρ a ha k).trans (hw x hxb)
  have hx₀ := fun x (hxb : x ∉ bad) a ha => (hrq x hxb) ▸ h0 x (hkeep x hxb) ρ a ha
  have hseries := fun x (hxb : x ∉ bad) P a ha => (hrq x hxb) ▸ hcoeff x P ρ a ha
  refine ⟨coeff,fun x => z x ρ,hkeep,hcoord,hx₀,hy,hseries,?_⟩
  intro Λ freq a₀ hf' ha'
  obtain ⟨H,shift,hper,hmark,hfr,hsh⟩ := hfreq (m j) freq a₀ hf' ha'
  refine ⟨H,shift,hper,hmark,?_⟩
  exact happrox ρ im him mark dir idx (fun x => z x ρ) bad
    (fun x h a ha k => (hy x h a ha k).choose)
    (fun x h a ha k => (hy x h a ha k).choose_spec.2)
    (fun x h a ha k => (hy x h a ha k).choose_spec.1) hcoord hx₀ coeff hseries freq a₀ H shift hper hmark hfr hsh

end Q484.ChartFull




