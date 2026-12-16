import Q484.Readout.CommonCharacterBound
import Q484.ChartFull.External
import Q484.Readout.CommonCharacter
import Q484.Geometry.ReceivingRegular
import Q484.Readout.CharacterBudget
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange NumberField Q484.Local MvPolynomial Matrix Q484.PositiveSection
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
theorem fwLetterBound {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {n r₀ : ℕ}
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (period z) = 0 ↔ ∀ k₀, ∃ a : ℤ, z k₀ = a)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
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
    (params : E.parameters (Fin n)) (good : chartGood params)
    {Idx : Type} [Fintype Idx] (f : A.variety.left ⟶ space Idx K) [IsClosedImmersion f]
    (hf₀ : f ≫ projection Idx K = A.variety.hom) (p₀ : Idx)
    (hbase : f ⁻¹ᵁ U K p₀ = A.variety.left.basicOpen disc)
    (R₀ : E.points) (hsil : SilvermanHeight (K := K) A) :
    let V := lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)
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
    ∃ (c a₂ a₁ : ℕ) (C₀ C₁ : ℝ), 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ᶠ b : ℕ in atTop,
    ∀ (R : ℕ → ℝ) (M₂ : ℕ → ℕ), Tendsto R atTop atTop →
    Tendsto (fun j => (M₂ j : ℝ) * (R j ^ b)⁻¹) atTop atTop →
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ᶠ j in atTop,
    ∀ {L : Type} [Field L] [NumberField L] [Algebra K L] {N l : ℕ} [NeZero N]
      (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
      (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
      (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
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
      ∀ (J : ℕ),
      ∀ {Y : Type} [Fintype Y] [DecidableEq Y]
        (τ : L →+* ℂ) (imagRoot : K) (_ : τ (algebraMap K L imagRoot) = Complex.I)
        (mark : V)
        (H : Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ)
        (m : Option (Fin n) → Fin n → ℤ) (a₀ : ℤ) (δ : ℂ)
        (_ : ∀ j y, H j (periodMatrix period t *ᵥ y) =
          2 * Real.pi * Complex.I * ∑ i, (m j i : ℂ) * y i)
        (_ : H none (t mark) = 2 * Real.pi * Complex.I * a₀ + δ)
        (L₀ : ℝ) (_ : 1 ≤ L₀) (_ : ∀ a k, ‖(m a k : ℂ)‖ ≤ L₀)
        (bits : ℕ) {W err : ℝ} (_ : 1 ≤ W)
        (S : Finset (Fin l → ℕ)) (_ : ∀ k ∈ S, (∑ l, k l) ≤ J)
        (_ : 0 ≤ err)
        (idx : Y ≃ FullGrid (Fin n) N × ↥S) (p : Equiv.Perm (FullGrid (Fin n) N))
        (bad : Finset (FullGrid (Fin n) N)),
        let A₀ := Real.exp (2 * ‖δ‖ + ∑ j, ‖characterDirection H δ i (fun j => e j) (Pi.single j 1)‖)
        let M := M₂ j
        let D := ((n+1) * (D₀ + d + 2) + 2) * (M + 1)
        let eta := (R j ^ b)⁻¹
        let B₀ := C₂ * (M : ℝ)^g * Real.exp (C₂ * L₀ * (eta ^ c)⁻¹)
        let T := Real.exp (C₀ * L₀ * (eta ^ a₂)⁻¹) + B₀ * eta⁻¹ * (1/2 : ℝ)^M
        let mass := ∑ a, ∑ k, ‖(H a).comp ((period.trans t).toLinearMap.comp u) (Pi.single k 1)‖
        let B := (P * (B₀ * (1 + eta⁻¹) * Q₀^M)) ^ (n+1) * Real.exp mass
        let H₀ := ((n+1 : ℕ) : ℝ) * (B₀ * eta⁻¹) * T ^ (n+1) * Real.exp (mass * W) +
          2 * Real.exp (C₁ * L₀ * (eta ^ a₁)⁻¹) ^ (n+1)
        let y := fun (x : FullGrid (Fin n) N) (v : Fin l → ℂ) a =>
          exp (t.symm (gridLog period t mark x a)) + exp (t.symm (fun k => (r : ℂ) * v (e a k)))
        let b := stationJetCoeff
          (fun x : FullGrid (Fin n) N =>
            Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue a₀ m x).val / N))
          (fun _ => fun j => characterDirection H δ i (fun j => e j) (Pi.single j 1))
        (r ≤ 1 / (2 * M₁ * W ^ m₀)) →
        (∀ x ∉ bad, rowHeight C Q label x τ * 2 ^ n ≤ W) →
        (∀ x ∉ bad, chartKeep C Q label x) →
        (∀ x ∉ bad, ∀ v, (∀ k, ‖v k‖ = 1) → ∀ a,
          ∃ hy : (y x v a).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen disc,
            4 * eta ≤ ‖frame coord (ambientEval U ((y x v a).toMul ≫ E.projection)
              (A.variety.left.basicOpen_le disc hy))‖ ∧
            ∀ k, z x τ v (.inr (a,k)) = ambientEval _ (y x v a).toMul hy
              (totalCoords E hU disc s hs (localizedFamily disc p₁ w) k)) →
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
  intro V U hU coord g ρ C
  obtain ⟨u,hu,hbase',hsect,hgrowth⟩ :=
    Q484.ChartFull.restrict_character E period exp hexp onto ker emb k₀ he q hq s hs externalFW
  unfold SectionBounds at hb
  obtain ⟨D₀,d,P,Q₀,hbnd⟩ := @hb (inferInstance : Algebra K ℂ)
  have hP := hbnd.1
  have hQ₀ := hbnd.2.1
  obtain ⟨c,a₂,a₁,C₀,C₁,hC₀,hC₁,hfw⟩ :=
    fwGrid E period exp onto ker t u hu hU disc s hs hbase' coord p₁ w hbnd hsect hgrowth
  obtain ⟨H₁,hH₁,a,b₀,m₀,M₁,hb₀,hM₁,hgrid⟩ :=
    commonCharacterBound C haff params good (receivingRegular_gen E _ _ hx hgen)
      f hf₀ p₀ (by rw [hbase]) R₀ hsil
  refine ⟨D₀,d,P,Q₀,u,hP,hQ₀,hu,H₁,hH₁,a,b₀,m₀,M₁,hb₀,hM₁,c,a₂,a₁,C₀,C₁,hC₀,hC₁,?_⟩
  filter_upwards [hfw] with b hfw'
  intro R M₂ hR hM
  obtain ⟨C₂,hC₂,hj⟩ := hfw' R M₂ hR hM
  refine ⟨C₂,hC₂,?_⟩
  filter_upwards [hj] with j hj'
  intro L _ _ _ N l _ Q label hinj ho hf i e r hr h1 hQ
  obtain ⟨I,weight,hI,hcost,hmax,hpos,hbudget,harch,z,hdir,hz,h0,ht,hletter⟩ :=
    hgrid Q label hinj ho hf i e r hr h1 hQ
  refine ⟨I,weight,hI,hcost,hmax,hpos,hbudget,harch,z,hdir,hz,h0,ht,?_⟩
  intro J Y _ _ τ imagRoot himagRoot mark H m a₀ δ hper hmark L₀ hL hm bits W err hW
    S hS herr idx p bad A₀ M D eta B₀ T mass B H₀ y b' hrW hw hkeep hy hmass hsize hbudget'
  obtain ⟨poly,hdeg,hpoly,happ⟩ :=
    hj' (N := N) mark r e m L₀ hL hm H hper (fun x => z x τ) bad
      (fun x hx' v hv a => (hy x hx' v hv a).choose) W
      (fun x hx' v hv a => (hy x hx' v hv a).choose_spec.2)
      (fun x hx' v hv a => (hy x hx' v hv a).choose_spec.1)
      (fun x hx' v hv k => (hz x τ v hv k).trans (hw x hx')) hmass
  exact hletter J τ imagRoot himagRoot period exp ker t mark H m a₀ δ hper hmark M bits D
    (B := B) (H₀ := H₀) hW S hS herr idx p bad hrW hw hkeep
    ⟨poly,characterDegree hdeg,hpoly,happ⟩ hsize hbudget'

end Q484.Readout

