import Q484.Readout.NodeKeep
import Q484.FourierCut.JetPolynomial
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct
namespace Q484.Readout
open Q484.FourierCut Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.TangentBase Q484.Scales
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
variable {Idx : Type} [Fintype Idx]

theorem nodeGridKeep
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp) {n : ℕ} {σ : Type} [Fintype σ]
    : ∀ (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (f : A.variety.left ⟶ space Idx K) (i : Idx) (hi : f ⁻¹ᵁ U K i ≠ ⊥)
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
    (hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U)
    {m D : ℕ → ℕ} (h : PaperScale m D) {power : ℕ} (hp : 2 ≤ power)
    {α : ℝ} (hα : 0 ≤ α) (d₀ k e₁ : ℕ) (he₁ : 0 < e₁),
    let l := Fintype.card (Fin 1 × Letter (Fin n))
    ∀ᶠ b : ℕ in atTop, ∀ T : ℝ, 0 ≤ T → ∀ᶠ j in atTop,
      let R := smoothR (m j)
      let N := m j ^ power
      let eta := 8 * (R ^ b)⁻¹
      let rho := (R ^ ((b : ℝ) + 1))⁻¹
      let P := precision α (m j) (D j)
      let H := ⌈P * R ^ ((d₀+6:ℕ):ℝ)⌉₊
      let s := ((d₀+6:ℕ):ℝ) + 1
      let q := ⌈P * R ^ (s + T + (k : ℝ) + 70)⌉₊
      let L := ⌈P * R ^ (s + T + (k : ℝ) + 70 + ((b:ℝ)+1) + 1)⌉₊
      let z := gridGenerators (E := E) exp e t 0 C
      0 < N ∧ 0 < eta ∧ rho ≤ eta ∧ ∀ [NeZero N],
      ∃ (bad : Finset (FullGrid (Fin n) N)) (S : Set (Fin l → ℝ)),
        bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n) N) ∧
        (∀ x ∉ bad, 3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N x)) Sᶜ) ∧
        (∀ x ∉ bad, ∀ a, (exp (t.symm (gridLog e t 0 x a))).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U) ∧
        generatorBalls z S eta rho ((2 : ℝ)^⌈R^2⌉₊) ∧
        0 < L ∧ 0 < ⌊R⌋₊ ∧ L * ⌊R⌋₊ ^ 40 ≤ N ∧ L ≤ m j ^ 2 ∧
        ∀ {F : Type} [Field F] (p : MvPolynomial (Unit ⊕ (Option (Fin n) × σ)) F)
          (ψ : F →+* ℂ) (J : ℕ), J ≤ m j * ⌈R⌉₊ ^ (k+65) →
          (∑ a ∈ p.support, ‖ψ (p.coeff a)‖) * ((2 : ℝ)^⌈R^2⌉₊)^p.totalDegree ≤ (2 : ℝ)^H →
          ∀ v : Fin l → Fin l → ℂ, (∀ i, (∑ a, ‖v i a‖) * (2 * Real.pi) ≤ (m j : ℝ)^e₁) →
          retainedJets S eta L H q J v (conjugatePolynomial ψ p z) := by
  intro e t f i hi base C hC m D h power hp α hα d₀ k e₁ he₁ l
  filter_upwards [nodeKeepThickening hexp hs e t 0 f i hi C hC h hp] with b hb
  intro T hT
  filter_upwards [hb, jet_chart_scale h hα (show 0 ≤ ((d₀+6:ℕ):ℝ) + 1 by positivity)
      hT (show 0 ≤ (b:ℝ)+1 by positivity) hp l e₁ k,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 2),
    h.m_top.eventually (eventually_ge_atTop 8), h.D_top.eventually (eventually_ge_atTop 1)]
    with j hj hc hR hm hD
  intro R N eta rho P H s q L z
  obtain ⟨hn,he,hr,hg⟩ := hj
  refine ⟨hn,he,hr,?_⟩
  intro inst
  obtain ⟨bad,S,hcard,hsep,hbox,hkeep,hz⟩ := hg
  have hm' : (8 : ℝ) ≤ m j := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m j := by linarith
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le hm1
    (Real.one_le_rpow (by exact_mod_cast hD) (by positivity))
  have hR' : 2 ≤ R := hR
  have hpos : 0 < R := by linarith
  have hlow : 1 ≤ P * R ^ ((d₀+6:ℕ):ℝ) :=
    one_le_mul_of_one_le_of_one_le hP (Real.one_le_rpow (by linarith) (by positivity))
  have hH : (H : ℝ) ≤ P * R ^ s := by
    refine (Nat.ceil_lt_add_one (zero_le_one.trans hlow)).le.trans ?_
    unfold s
    rw [Real.rpow_add_one hpos.ne', ← mul_assoc]
    nlinarith
  have hK : 1 ≤ (m j : ℝ)^e₁ := one_le_pow₀ hm1
  have hpi : 2 * Real.pi ≤ (m j : ℝ)^e₁ := by
    have hk : (m j : ℝ) ≤ (m j : ℝ)^e₁ := by
      simpa only [pow_one] using pow_le_pow_right₀ hm1 (show 1 ≤ e₁ from he₁)
    linarith [Real.pi_lt_four]
  have hh := hc H 0 ((m j : ℝ)^e₁) eta rho hH (Nat.zero_le _) hK le_rfl hr le_rfl
  refine ⟨bad,S,hcard,hsep,hkeep,hz,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,?_⟩
  intro F _ p ψ J hJ hmass v hv
  obtain ⟨hl,_,_,_,hcut,cost,hbq,hd⟩ :=
    hc H J ((m j : ℝ)^e₁) eta rho hH hJ hK le_rfl hr le_rfl
  exact polynomial_truncation ψ p z le_rfl (one_le_pow₀ (by norm_num)) hz hmass he
    (show 0 < rho by unfold rho; positivity) he hbox hl hK hcut cost hbq hd v hpi hv

end Q484.Readout

