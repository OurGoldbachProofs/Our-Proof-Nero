import Q484.Local.SectionGaussIdentity
import Q484.Local.ZeroGridUniform
import Q484.Geometry.ReceivingRegular
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
open Q484.Geometry Q484.Spread Q484.Readout Q484.Arch Q484.TangentBase Q484.Division
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
  {n : ℕ} {M : Type} [NontriviallyNormedField M] [CharZero M] [Algebra K M]
  (params : E.parameters (Fin n)) (good : chartGood params)
  (eₚ : (Fin n → M) → E.ambientPoints M)
  {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
  (C : RegularChart E.total base J) (H δ : ℝ)

/-- Every choice of invariant directions gives the same convergent expansion. -/
def jetControl [Algebra K ℂ] : Prop :=
  ∀ (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)),
    SectionDirectionsL (E := E) C params good D →
    ∀ {F : Type} [Field F] [CharZero F] [Algebra K F] (τ : F →ₐ[K] ℂ)
      (y : E.ambientPoints F) (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U)
      (σ : F →ₐ[K] M),
      (∀ j, ‖σ (sectionValue C.U (C.coord j) y.toMul.left hy)‖ ≤ H) →
      ∃ hm : ∀ z : Fin n → M, ‖z‖ ≤ δ →
          (receivingPoints E σ y + eₚ z).toMul.left (⊥ : PrimeSpectrum M) ∈ C.U,
      ∀ i, let b := fun m => σ (sectionJet C D y hy (C.coord i) m);
           (∀ m, ‖b m‖ * δ ^ (∑ j, m j) ≤ H) ∧
           ∀ z : Fin n → M, ∀ hz : ‖z‖ ≤ δ,
             Summable (fun m => ‖b m * ∏ j, z j ^ m j‖) ∧
             sectionValue C.U (C.coord i) (receivingPoints E σ y + eₚ z).toMul.left (hm z hz) =
               ∑' m, b m * ∏ j, z j ^ m j

variable [Algebra K ℂ]
theorem jetControl_exists (p : ℕ) [Fact p.Prime] [CompleteSpace M]
    [NormedAlgebra ℚ_[p] M] [IsUltrametricDist M]
    (hc : E.goodParameters params)
    (he : ContinuousAt eₚ 0) (he0 : eₚ 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin n → M) × (Fin n → M)), eₚ (z.1 + z.2) = eₚ z.1 + eₚ z.2)
    (hd : HasFDerivAt (E.ambientCoord params ∘ eₚ) (ContinuousLinearMap.id M (Fin n → M)) 0)
    (han : AnalyticAt M (E.ambientCoord params ∘ eₚ) 0)
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hU : IsAffineOpen C.U)
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) C.coord)) (hH : 0 < H) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      (∀ x y : Fin n → M, ‖x‖ ≤ δ → ‖y‖ ≤ δ → eₚ (x + y) = eₚ x + eₚ y) ∧
      jetControl E params good eₚ C H δ := by
  letI := (sectionConstants C).toAlgebra
  obtain ⟨D,P,hP,hD,_⟩ := sectionPolynomialL (E := E) C hU params good gen
  obtain ⟨r,hr,series⟩ :=
    Q484.Mixed.section_jet_gauss p M E params hc eₚ he he0 ha hd han C hU gen hexp H hH D hD
  obtain ⟨s,hs,add⟩ := Metric.eventually_nhds_iff.mp ha
  let δ := min r (min 1 (s / 2))
  have hδ : 0 < δ := lt_min hr (lt_min one_pos (half_pos hs))
  have le : δ ≤ r := min_le_left _ _
  refine ⟨δ,hδ,(min_le_right _ _).trans (min_le_left _ _),?_,?_⟩
  · intro x y hx hy
    apply add (y := (x,y))
    rw [dist_zero_right, Prod.norm_def]
    exact lt_of_le_of_lt (max_le hx hy) (lt_of_le_of_lt
      ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hs))
  · intro Δ hΔ F _ _ _ τ y hy σ hv
    obtain ⟨hm,hsum⟩ := series τ y hy σ hv
    refine ⟨fun z hz => hm z (hz.trans le),?_⟩
    intro i
    have eq := Q484.Local.sectionJet_unique C params good hexp τ hΔ hD y hy (C.coord i)
    dsimp only
    rw [eq]
    obtain ⟨bound,value⟩ := hsum i
    refine ⟨fun a => le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hδ.le le _) (norm_nonneg _)) (bound a),?_⟩
    exact fun z hz => value z (hz.trans le)

end Q484.Main
