import Q484.Readout.RealLetterBound
import Q484.Readout.RealLetter
import Q484.Readout.GridCenters
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Readout
open Q484.Main Q484.Scales
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange NumberField Q484.Local MvPolynomial Matrix Q484.PositiveSection
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
theorem sampledLetterBound {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {n r₀ : ℕ}
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (period z) = 0 ↔ ∀ k₀, ∃ a : ℤ, z k₀ = a)
    (emb : A.variety.left ⟶ space (Fin r₀) K) [IsClosedImmersion emb] (k₀ : Fin r₀)
    (he : emb ≫ projection (Fin r₀) K = A.variety.hom)
    (hi : pointSupport A.variety A.origin ∈ emb ⁻¹ᵁ U K k₀)
    (q : poly K k₀ →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K k₀))
    (hq : ∀ a, q a = emb.app (U K k₀) (chartEquiv K k₀ a))
    (s : (emb ⁻¹ᵁ U K k₀).toScheme ⟶ E.total.left)
    (hs : s ≫ E.projection.left = (emb ⁻¹ᵁ U K k₀).ι)
    (externalFW : Q484.ChartFull.characterSection84 E emb k₀ q)
    {BIdx CIdx : Type} [Fintype BIdx] [Fintype CIdx] (disc : Γ(A.variety.left, emb ⁻¹ᵁ U K k₀))
    (p₁ : BIdx → Γ(A.variety.left, emb ⁻¹ᵁ U K k₀))
    (w : CIdx → Γ(A.variety.left, emb ⁻¹ᵁ U K k₀))
    (hb : SectionBounds K (fun k => q (X k)) p₁ w disc)
    {x₀ : fieldSource K ⟶ E.total}
    (hx : pointSupport E.total x₀ ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen disc)
    (haff : IsAffineOpen (E.projection.left ⁻¹ᵁ A.variety.left.basicOpen disc))
    (hgen : Function.Surjective (MvPolynomial.aeval (R := K)
      (totalCoords E ((affine_U K k₀).preimage emb) disc s hs (localizedFamily disc p₁ w))))
    : ∀ (params : E.parameters (Fin n)) (good : chartGood params)
    {Idx : Type} [Fintype Idx] (f : A.variety.left ⟶ space Idx K) [IsClosedImmersion f]
    (hf₀ : f ≫ projection Idx K = A.variety.hom) (p₀ : Idx)
    (hbase : f ⁻¹ᵁ U K p₀ = A.variety.left.basicOpen disc)
    (R₀ : E.points) (hsil : SilvermanHeight (K := K) A)
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    {scale aux : ℕ → ℕ} (hscale : PaperScale scale aux) {k : ℕ} (hk : 0 < k),
    let V := lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)
    let t := baseCoordinates ℂ params good
    let U := emb ⁻¹ᵁ U K k₀
    let hU := (affine_U K k₀).preimage emb
    let coord := fun k => q (X k)
    let g := Module.finrank K (lieSpace A.variety A.origin)
    let ρ := (BIdx ⊕ CIdx ⊕ Unit) ⊕ Fin E.degree
    let C := receivingRegular E _ (totalCoords E hU disc s hs (localizedFamily disc p₁ w)) hx
    ∃ (D₀ d : ℕ) (P Q₀ : ℝ) (u : (Fin E.degree → ℂ) →ₗ[ℂ] (Fin n → ℂ)),
    0 ≤ P ∧ 1 ≤ Q₀ ∧ (∀ v, exp (period (u v)) = E.ambientKernel ℂ v) ∧
    ∃ H : ℝ, 0 ≤ H ∧
    ∃ (a b₀ m₀ : ℕ) (M₁ : ℝ), 0 < b₀ ∧ 1 ≤ M₁ ∧
    ∃ (B₃ T₃ : ℝ) (r₃ : ℕ), 1 ≤ B₃ ∧ 1 ≤ T₃ ∧
    ∃ (c a₂ a₁ : ℕ) (C₀ C₁ : ℝ), 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ᶠ b : ℕ in atTop,
    let R := fun j => smoothR (scale j)
    ∀ (M₂ : ℕ → ℕ),
    Tendsto (fun j => (M₂ j : ℝ) * (R j ^ b)⁻¹) atTop atTop →
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ᶠ j in atTop,
    let N := scale j ^ k
    let eta := (R j ^ b)⁻¹
    0 < N ∧ 0 < eta ∧ 8 * eta ≤ 1 ∧ ∀ [NeZero N],
    ∃ bad : Finset (FullGrid (Fin n) N),
    bad.card * ⌊R j⌋₊ ^ 40 ≤ 2 * Fintype.card (FullGrid (Fin n) N) ∧
    ∀ {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra K L] [Algebra K Ω]
      [Algebra L Ω] [IsScalarTower K L Ω] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ] {l : ℕ}
      (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
      (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
      (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
      (_ : towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total Q) = exp ((N : ℂ)⁻¹ • mark))
      (_ : ∀ v, towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total (label v)) =
        periodValue (exp.comp period.toLinearMap.toAddMonoidHom) N v)
      (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l)
      (r : ℝ) (_ : 0 < r) (_ : r ≤ 1)
      (_ : N • Q = restrictPoints E.total (fieldPointArrow K L) R₀),
    ∃ (I : FullGrid (Fin n) N → Ideal (𝓞 L)) (weight : FullGrid (Fin n) N → InfinitePlace L → ℝ),
      (∀ x, I x ≠ ⊥) ∧ (∀ x, normalizedLogNorm (I x) ≤ H * (1 + Real.log N) + Real.log N) ∧
      (∀ x, Q484.Local.maximalRow C Q label x (I x)) ∧
      (∀ x w, 0 ≤ weight x w) ∧
      (∀ x, coefficientCost ∅ (fun _ => 0) (weight x) ≤ H * (1 + Real.log N)) ∧
      (∀ x (w : InfinitePlace L), rowHeight C Q label x w.embedding ≤ 2 * Real.exp (weight x w)) ∧
    let rad := fun x ψ => rowGridRadius C Q label x ψ r M₁ m₀
    ∃ z : FullGrid (Fin n) N → (L →+* ℂ) → (Fin l → ℂ) → Unit ⊕ (Option (Fin n) × ρ) → ℂ,
      gridDirections (E := E) C params good Q label e rad z ∧
      (∀ x ψ v, (∀ j, ‖v j‖ = 1) → ∀ l, ‖z x ψ v l‖ ≤ rowHeight C Q label x ψ * 2 ^ n) ∧
      (∀ x, chartKeep C Q label x → ∀ ψ v, (∀ l, ‖v l‖ = 1) →
        z x ψ v (.inl ()) = (x.1.val : ℂ) / N + (rad x ψ : ℂ) * v i) ∧
      (∀ x, chartKeep C Q label x → ∀ (ψ : L →+* ℂ) (v : Fin l → ℂ) j u w, (∀ l, ‖v l‖ = 1) →
        sectionTube C params good ψ (gridBlock Q label x j) (C.coord u)
          (fun l => (rad x ψ : ℂ) * v (e j l)) w → z x ψ v (.inr (j,u)) = w) ∧
      let τ := (conjugateEmbedding K L Ω 1).toRingHom
      ∀ (J : ℕ),
      ∀ {Y : Type} [Fintype Y] [DecidableEq Y]
        (imagRoot : K) (_ : τ (algebraMap K L imagRoot) = Complex.I)
        (H : Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ)
        (m : Option (Fin n) → Fin n → ℤ) (a₀ : ℤ) (δ : ℂ)
        (_ : ∀ j y, H j (periodMatrix period t *ᵥ y) =
          2 * Real.pi * Complex.I * ∑ i, (m j i : ℂ) * y i)
        (_ : H none (t mark) = 2 * Real.pi * Complex.I * a₀ + δ)
        (L₀ : ℝ) (_ : 1 ≤ L₀) (_ : ∀ a k, ‖(m a k : ℂ)‖ ≤ L₀)
        (bits : ℕ) {W err : ℝ} (_ : 1 ≤ W)
        (S : Finset (Fin l → ℕ)) (_ : ∀ k ∈ S, (∑ l, k l) ≤ J)
        (_ : 0 ≤ err)
        (idx : Y ≃ FullGrid (Fin n) N × ↥S) (p : Equiv.Perm (FullGrid (Fin n) N)),
        let A₀ := Real.exp (2 * ‖δ‖ + ∑ j, ‖characterDirection H δ i (fun j => e j) (Pi.single j 1)‖)
        let M := M₂ j
        let D := ((n+1) * (D₀ + d + 2) + 2) * (M + 1)
        let B₀ := C₂ * (M : ℝ)^g * Real.exp (C₂ * L₀ * (eta ^ c)⁻¹)
        let T := Real.exp (C₀ * L₀ * (eta ^ a₂)⁻¹) + B₀ * eta⁻¹ * (1/2 : ℝ)^M
        let mass := ∑ a, ∑ k, ‖(H a).comp ((period.trans t).toLinearMap.comp u) (Pi.single k 1)‖
        let B := (P * (B₀ * (1 + eta⁻¹) * Q₀^M)) ^ (n+1) * Real.exp mass
        let H₀ := ((n+1 : ℕ) : ℝ) * (B₀ * eta⁻¹) * T ^ (n+1) * Real.exp (mass * W) +
          2 * Real.exp (C₁ * L₀ * (eta ^ a₁)⁻¹) ^ (n+1)
        let b := stationJetCoeff
          (fun x : FullGrid (Fin n) N =>
            Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue a₀ m x).val / N))
          (fun _ => fun j => characterDirection H δ i (fun j => e j) (Pi.single j 1))
        (r ≤ 1 / (2 * M₁ * W ^ m₀)) →
        r < eta / T₃ →
        max 2 (B₃ * ((8 * eta)^r₃)⁻¹) * 2 ^ n ≤ W →
        8 * (mass * W) ≤ (M : ℝ) →
        8 * (‖δ‖ * W) ≤ (M : ℝ) →
        2 / (2 : ℝ) ^ bits * (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) * W ^ D) +
            (H₀ * Real.exp (‖δ‖ * W) + 2 * A₀) * (1 / 2 : ℝ) ^ M ≤ err →
        ∃ U : Matrix Y Y L,
          jetPresentationBound S idx p (algebraMap K L imagRoot) bits D rad z U (B * Real.exp ‖δ‖ + 2 / (2 : ℝ) ^ bits) ∧
          (∀ y x, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 L)} *
            ((I (p.symm (idx y).1))^D * ((I (p.symm (idx y).1))^a * Ideal.span {(b₀ : 𝓞 L)})^J * factorialIdeal J)) (U y x)) ∧
          (∀ (ψ : L →+* ℂ) y x, ‖ψ (U y x)‖ ≤
            (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) *
              (B * Real.exp ‖δ‖ + 2 / (2 : ℝ) ^ bits)) * ((rowHeight C Q label (p.symm (idx y).1) ψ * 2 ^ n)^D / rad (p.symm (idx y).1) ψ ^ J)) ∧
          ∀ g : L ≃ₐ[K] L, ∃ M₀ E₀ : Matrix Y Y ℂ, U.map (τ.comp g.toRingEquiv.toRingHom) =
            shiftedJet S idx p (fun x => b (fullGridPerm label hi ho Q hf g x)) + M₀ + E₀ ∧
            M₀.rank ≤ bad.card * S.card ∧ ∀ y x, ‖E₀ y x‖ ≤ err / r ^ J := by
  intro params good Idx _ f _ hf₀ p₀ hbase R₀ hsil mark scale aux hscale k hk
  intro V t U hU coord g ρ C
  obtain ⟨D₀,d,P,Q₀,u,hP,hQ₀,hu,H₁,hH₁,a,b₀,m₀,M₁,hb₀,hM₁,c,a₂,a₁,C₀,C₁,hC₀,hC₁,hfw⟩ :=
    realLetterBound E period exp hexp onto ker emb k₀ he hi q hq s hs externalFW disc p₁ w hb
      hx haff hgen params good f hf₀ p₀ hbase R₀ hsil
  obtain ⟨B₃,T₃,r₃,hB,hT,hcenters⟩ := gridCenters hexp onto period params good mark
    emb k₀ q hq hU disc f p₀ hbase s hs p₁ w hx hscale hk
  refine ⟨D₀,d,P,Q₀,u,hP,hQ₀,hu,H₁,hH₁,a,b₀,m₀,M₁,hb₀,hM₁,B₃,T₃,r₃,hB,hT,
    c,a₂,a₁,C₀,C₁,hC₀,hC₁,?_⟩
  filter_upwards [hfw,hcenters] with b hfw' hcenters'
  intro R M₂ hM
  obtain ⟨C₂,hC₂,hj⟩ := hfw' R M₂ (smooth_top.comp hscale.m_top) hM
  refine ⟨C₂,hC₂,?_⟩
  filter_upwards [hj,hcenters'] with j hj' hcenter
  intro N eta
  obtain ⟨hn,heta,he1,hrows⟩ := hcenter
  refine ⟨hn,heta,he1,?_⟩
  intro inst
  obtain ⟨bad,hcard,hgood⟩ := hrows
  refine ⟨bad,hcard,?_⟩
  intro L Ω _ _ _ _ _ _ _ _ _ l Q label hinj ho hf hmark hl i e r hr h1 hQ
  obtain ⟨I,weight,hI,hcost,hmax,hpos,hbudget,harch,z,hdir,hz,h0,ht,hletter⟩ :=
    hj' (Ω := Ω) Q label hinj ho hf mark hmark hl i e r hr h1 hQ
  refine ⟨I,weight,hI,hcost,hmax,hpos,hbudget,harch,z,hdir,hz,h0,ht,?_⟩
  intro τ J Y _ _ imagRoot himagRoot H m a₀ δ hper hδ L₀ hL hm bits W err hW
    S hS herr idx p A₀ M D B₀ T mass B H₀ b' hrW hrr hWW hmass hsize hbudget'
  exact hletter J imagRoot himagRoot H m a₀ δ hper hδ L₀ hL hm bits hW S hS herr idx p bad
    hrW (eta / T₃) (max 2 (B₃ * ((8 * eta)^r₃)⁻¹))
    (div_pos heta (zero_lt_one.trans_le hT)) hrr (le_max_left _ _) hWW
    (fun x h => (hgood x h).1)
    (fun x h a k => ((hgood x h).2 a k).trans (le_max_right _ _)) hmass hsize hbudget'

end Q484.Readout

