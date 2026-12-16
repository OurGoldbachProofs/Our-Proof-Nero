import Q484.ChartFull.Scaled
import Q484.ChartFull.RoundPhase
import Q484.ChartFull.External
import Q484.PositiveSection.LetterFamily
import Q484.Readout.LetterCutoff
import Q484.Readout.CharacterBounds
import Q484.Readout.CharacterBudget

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.ChartFull
open Q484.Scales Q484.PositiveSection Q484.Smooth Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

theorem projective_interior {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {n r : ℕ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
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
    
    [Fintype BIdx] [Fintype CIdx] {m aux : ℕ → ℕ} (h : PaperScale m aux)
    (l : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    let V := lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)
    let U := emb ⁻¹ᵁ U K i
    let hU := (affine_U K i).preimage emb
    let coord := fun k => q (X k)
    let σ := Unit ⊕ (Option (Fin n) × ((BIdx ⊕ CIdx ⊕ Unit) ⊕ Fin E.degree))
    ∀ᶠ b : ℕ in atTop, ∀ (v w₀ : ℕ) (T : ℝ), ∀ᶠ d : ℕ in atTop,
    ∀ᶠ j in atTop,
    let R := smoothR (m j)
    let rad := 1 / R^v
    let eta := (R^b)⁻¹
    ∃ bits : ℕ, (bits:ℝ) ≤ (m j:ℝ)*R^(d+3) ∧
    ∀ {F : Type} [Field F] (ρ : F →+* ℂ) (im : F) (him : ρ im = Complex.I) {N : ℕ} [NeZero N] (mark : V) (dir : Option (Fin n) → Fin n ↪ Fin l) (idx : Fin l)
      (z : FullGrid (Fin n) N → (Fin l → ℂ) → σ → ℂ) (bad : Finset (FullGrid (Fin n) N)),
    let y := fun (x : FullGrid (Fin n) N) (a : Fin l → ℂ) h =>
      exp (t.symm (gridLog e t mark x h)) + exp (t.symm (fun k => (rad : ℂ) * a (dir h k)))
    ∀ (hy : ∀ x ∉ bad, ∀ a, (∀ k, ‖a k‖ = 1) → ∀ h, (y x a h).toMul.left (⊥ : PrimeSpectrum ℂ) ∈
        E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ),
      (∀ x (hx : x ∉ bad) a (ha : ∀ k, ‖a k‖ = 1) h i, z x a (.inr (h,i)) =
        ambientEval _ (y x a h).toMul (hy x hx a ha h)
          (totalCoords E hU δ s hs (localizedFamily δ p w) i)) →
      (∀ x (hx : x ∉ bad) a (ha : ∀ k, ‖a k‖ = 1) h, 4 * eta ≤ ‖frame coord
        (ambientEval U ((y x a h).toMul ≫ E.projection)
          (A.variety.left.basicOpen_le δ (hy x hx a ha h)))‖) →
      (∀ x ∉ bad, ∀ a, (∀ k, ‖a k‖ = 1) → ∀ i, ‖z x a i‖ ≤ R^w₀) →
      (∀ x ∉ bad, ∀ a, (∀ k, ‖a k‖ = 1) →
        z x a (.inl ()) = (x.1.val : ℂ) / N + (rad : ℂ) * a idx) →
    ∀ (coeff : FullGrid (Fin n) N → MvPolynomial σ F → (Fin l → ℕ) → F),
      (∀ x ∉ bad, ∀ P a, (∀ k, ‖a k‖ = 1) →
        HasSum (fun h => ρ (coeff x P h) * (rad : ℂ) ^ (∑ k, h k) * ∏ k, a k ^ h k)
          (eval (z x a) (MvPolynomial.map ρ P))) →
    ∀ {Λ : Type} (freq : Λ → Option (Fin n) → Fin n → ℤ) (a₀ : Λ → ℤ)
      (H : Λ → Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ) (shift : Λ → ℂ),
      (∀ u h a, H u h (periodMatrix e t *ᵥ a) =
        2 * Real.pi * Complex.I * ∑ k, (freq u h k : ℂ) * a k) →
      (∀ u, H u none (t mark) = 2 * Real.pi * Complex.I * a₀ u + shift u) →
      (∀ u h k, ‖(freq u h k : ℂ)‖ ≤ L*m j) → (∀ u, ‖shift u‖ ≤ L*m j) →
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
  intro V U hU coord σ
  obtain ⟨u,hu,hbase,hsect,hgrowth⟩ :=
    restrict_character E e exp hexp onto ker emb i he q hq s hs externalFW
  unfold SectionBounds at hb
  obtain ⟨D₀,d₀,P,Q,hbnd⟩ := @hb (inferInstance : Algebra K ℂ)
  have hP := hbnd.1
  have hQ := hbnd.2.1
  obtain ⟨c,a₂,a₁,C₀,C₁,hC₀,hC₁,hfw⟩ :=
    fwGrid E e exp onto ker t u hu hU δ s hs hbase coord p w hbnd hsect hgrowth
  filter_upwards [hfw] with b hfw'
  intro v w₀ T
  filter_upwards [eventually_ge_atTop 42,eventually_ge_atTop ⌈T⌉₊,
    eventually_ge_atTop b,eventually_ge_atTop w₀,eventually_ge_atTop (b*c),
    eventually_ge_atTop (b*a₂),eventually_ge_atTop (b*a₁)] with d hd ht hb' hw hc h₂ h₁
  let M := fun j => ⌈(m j:ℝ)*smoothR (m j)^((d+1:ℕ):ℝ)⌉₊
  have hm := letterCutoff h b (a := 0) (s := ((d+1:ℕ):ℝ)) le_rfl (by positivity)
  simp only [precision,mul_zero,Real.rpow_zero,mul_one] at hm
  obtain ⟨C,hC,hj⟩ := hfw' _ M (smooth_top.comp h.m_top) hm
  let A₀ := ((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q) + 2)
  have ha : 0 ≤ A₀ := by have := Real.log_nonneg hQ; unfold A₀; positivity
  let Cdeg := (n+1)*(D₀+d₀+2)+2
  have hf := letterFamily e t u l h (α := 0) le_rfl (Module.finrank K (lieSpace A.variety A.origin))
    b w₀ c a₂ a₁ d hb' hw hc h₂ h₁ hC₀ hC₁ hC hP hQ hL
  simp only [precision,mul_zero,Real.rpow_zero,mul_one] at hf
  filter_upwards [hj,hf,scaled_interior (σ := σ) h Cdeg v w₀ d l hd T
    ((Nat.le_ceil T).trans (Nat.cast_le.mpr ht)) ha (zero_le_one.trans hL),
    h.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1)] with j hgrid hbudget hscaled hm1 hr
  intro R rad eta
  let D := Cdeg*(M j+1)
  let bits := D*(Fintype.card σ+w₀*⌈Real.logb 2 R⌉₊)+1+M j/2+1
  obtain ⟨hbits,hscale⟩ := hscaled
  refine ⟨bits,hbits,?_⟩
  intro F _ ρ im him N _ mark dir idx z bad y hy hz hframe hw' hx coeff hcoeff Λ freq a₀ H shift hper hmark hfreq hshift J hJ S hS target
  have hL₀ : 1 ≤ L * m j := one_le_mul_of_one_le_of_one_le hL (by exact_mod_cast hm1)
  obtain ⟨hbound,hmass,hsize,herr⟩ := hbudget D (Fintype.card σ) idx (fun h => dir h)
    H freq shift (L*m j) hL₀ le_rfl hper hfreq hshift
  choose polys hdeg hpoly happ using fun a => hgrid (N := N) mark rad dir (freq a) (L*m j)
    hL₀ (hfreq a) (H a) (hper a) z bad hy (R^w₀) hz hframe hw' (hmass a)
  let f := fun a x v => ∏ h, character e exp (freq a h) (y x v h)
  have hr1 : 1 ≤ R := hr
  have hrad : 0 < rad := one_div_pos.mpr (pow_pos (zero_lt_one.trans_le hr1) _)
  have hr' : rad ≤ 1 := (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hr1 : 1 ≤ R^v)).trans (by simp)
  let B₀ := C * (M j : ℝ)^(Module.finrank K (lieSpace A.variety A.origin)) *
    Real.exp (C * (L*m j) * (eta ^ c)⁻¹)
  let T₀ := Real.exp (C₀ * (L*m j) * (eta ^ a₂)⁻¹) + B₀ * eta⁻¹ * (1/2 : ℝ)^(M j)
  let mass := fun a => ∑ h, ∑ k,
    ‖(H a h).comp ((e.trans t).toLinearMap.comp u) (Pi.single k 1)‖
  let err := fun a => ((n+1 : ℕ) : ℝ) * (B₀ * eta⁻¹) * T₀ ^ (n+1) * Real.exp (mass a * R^w₀) +
    2 * Real.exp (C₁ * (L*m j) * (eta ^ a₁)⁻¹) ^ (n+1)
  refine hscale ρ im him polys (fun a => additiveCorrection (shift a))
    (fun a => phaseDegree (shift a) (characterDegree (hdeg a)))
    (fun a z hz => (hpoly a z hz).trans (hbound a))
    (fun a => phaseNorm (hshift a)) J hJ S hS z f bad err ?_ coeff target hcoeff ?_
  · intro a x hx' v hv
    have hnorm := (characterBounds e exp ker t mark (H a) (freq a) (a₀ a) (shift a)
      (hper a) (hmark a) idx dir rad hrad hr' S (Equiv.refl _) 1).1 x v hv
    exact phaseBudget (polys a) (shift a) (M j) bits D (z x v) (f a x v)
      (hw' x hx' v hv) (happ a x hx' v hv) (hsize a) (herr a) hnorm
  · intro a x hx' v hv
    exact correctedCharacterJet e exp ker t mark (H a) (freq a) (a₀ a) (shift a)
      (hper a) (hmark a) idx (fun h => dir h) x rad v (z x v) (hx x hx' v hv)

end Q484.ChartFull



