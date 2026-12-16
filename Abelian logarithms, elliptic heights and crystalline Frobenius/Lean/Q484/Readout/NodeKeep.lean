import Q484.Readout.ChartKeep
import Q484.FourierCut.GridBalls
import Q484.FourierCut.PoleScale
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct
namespace Q484.Readout
open Q484.FourierCut Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.TangentBase Q484.Scales
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
variable {Idx : Type} [Fintype Idx]

theorem nodeKeepThickening
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp) {n : ℕ} {σ : Type} [Fintype σ]
    : ∀ (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (u : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (f : A.variety.left ⟶ space Idx K) (i : Idx) (hi : f ⁻¹ᵁ U K i ≠ ⊥)
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
    (hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U)
    {m D : ℕ → ℕ} (h : PaperScale m D) {power : ℕ} (hp : 2 ≤ power),
    let d := Fintype.card (Fin 1 × Letter (Fin n))
    ∀ᶠ b : ℕ in atTop, ∀ᶠ j in atTop,
      let R := smoothR (m j)
      let N := m j ^ power
      let eta := 8 * (R ^ b)⁻¹
      let rho := (R ^ ((b : ℝ) + 1))⁻¹
      0 < N ∧ 0 < eta ∧ rho ≤ eta ∧ ∀ [NeZero N],
      ∃ (bad : Finset (FullGrid (Fin n) N)) (S : Set (Fin d → ℝ)),
        bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n) N) ∧
        (∀ x ∉ bad, 3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (flattenOne n N x)) Sᶜ) ∧
        (∀ y ∈ S, ∀ l, eta ≤ y l ∧ y l ≤ 1 - eta) ∧
        (∀ x ∉ bad, ∀ a, (exp (t.symm (gridLog e t u x a))).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U) ∧
        generatorBalls (gridGenerators (E := E) exp e t u C) S eta rho ((2 : ℝ)^⌈R^2⌉₊) := by
  intro e t u f i hi base C hC m D h power hp d
  obtain ⟨B,r,hB,hballs⟩ := grid_balls hexp e t u (fun _ : Fin 1 => f) (fun _ => i) C 0 hC
  filter_upwards [grid_poles hexp hs e t u (fun _ : Fin 1 => f) (fun _ => i)
    (fun _ => hi) h (show 0 < power by omega)] with b hb
  filter_upwards [hb,pole_scale_bound h (show 1 ≤ B by linarith) (Nat.cast_nonneg (α := ℝ) b) r]
    with j hj hscale
  intro R N eta rho
  obtain ⟨hn,he,hle,hg⟩ := hj
  dsimp only at hscale
  rw [Real.rpow_natCast] at hscale
  have hr : 0 < R := smoothR_pos _
  have hm : (R ^ b)⁻¹ ≤ eta := le_mul_of_one_le_left (by positivity) (by norm_num)
  refine ⟨hn,he,hscale.1.trans hm,?_⟩
  intro inst
  obtain ⟨bad,S,hcard,hsep,hbox,hf⟩ := hg
  refine ⟨bad,S,hcard,hsep,hbox,?_,?_⟩
  · intro x hx a
    have hd : 0 < Fintype.card (Fin 1 × Letter (Fin n)) := by rw [flattenOne_dim]; omega
    have hp := (subsite hd he he (hsep x hx) hbox
      (fun y => projectiveNorm (projectPoint E f
        (exp (t.symm (gridComplexLift e t u (0 : Fin 1) a (complexify y))))) i)
      (fun y hy => hf y hy a 0)).2
    change eta ≤ projectiveNorm (projectPoint E f (exp (t.symm
      (gridComplexLift e t u (0 : Fin 1) a
        (fun v => (Q484.FourierCut.gridPoint (fullGridFlatten (Fin n) N 1 (fun _ => x)) v : ℂ)))))) i at hp
    rw [gridComplexLift_gridPoint] at hp
    exact hC ((projectiveNorm_pos _ i).mp (he.trans_le hp))
  have hρ : rho ≤ eta / (2 * B) :=
    hscale.2.1.trans (div_le_div_of_nonneg_right hm (by linarith))
  have hw : B * (eta ^ r)⁻¹ ≤ (2 : ℝ)^⌈R^2⌉₊ := by
    refine le_trans ?_ hscale.2.2
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact (inv_le_inv₀ (pow_pos he _) (by positivity)).mpr (pow_le_pow_left₀ (by positivity) hm _)
  intro x hx
  obtain ⟨ha,hu⟩ := hballs eta S he hle hbox hf x hx
  exact ⟨fun l => (ha l).mono (Metric.closedBall_subset_closedBall hρ),
    fun y hy l => (hu y (Metric.closedBall_subset_closedBall hρ hy) l).trans hw⟩

theorem nodeKeep {L : Type} [Field L] [Algebra K L]
    {n N : ℕ} [NeZero N] {σ : Type} [Fintype σ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
    (label : (Fin n → ZMod N) →+ fieldRows E.total L) (ψ : L →ₐ[K] ℂ)
    (x : FullGrid (Fin n) N) (y : Option (Fin n) → fieldRows E.total ℂ)
    (hy : ∀ a, restrictPoints E.total (embeddingArrow ψ) (gridBlock 0 label x a) = y a)
    (hm : ∀ a, (y a).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U) :
    chartKeep C 0 label x := by
  intro a
  have ha := hm a
  rw [← hy a] at ha
  change (gridBlock 0 label x a).toMul.left
    ((Spec.map (CommRingCat.ofHom ψ.toRingHom)) (⊥ : PrimeSpectrum ℂ)) ∈ C.U at ha
  rw [show (Spec.map (CommRingCat.ofHom ψ.toRingHom)) (⊥ : PrimeSpectrum ℂ) =
    (⊥ : PrimeSpectrum L) from Subsingleton.elim _ _] at ha
  exact ha

end Q484.Readout

