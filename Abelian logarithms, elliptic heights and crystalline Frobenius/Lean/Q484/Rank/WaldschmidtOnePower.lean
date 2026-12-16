import Q484.Rank.WaldschmidtAll
import Q484.Rank.PowerProjection
import Q484.Rank.ComponentDense
namespace Q484.Rank
open Module Q484.Geometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] AbelianVariety.ambientTopology
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

/-- Geometric-point form of the rational annihilator consequence of Poincaré
reducibility. Only proper connected subgroups defined over ℚ are tested. -/
def rationalAnnihilators (P : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K] : Prop :=
  letI := baseTopology P K
  ∀ H : AddSubgroup (P.pointsOver K), IsClosed (H : Set (P.pointsOver K)) →
    IsConnected (H : Set (P.pointsOver K)) →
    (∀ σ : K ≃ₐ[ℚ] K, ∀ y ∈ H, σ • y ∈ H) → H ≠ ⊤ →
    ∃ s : endRing P K, s ≠ 0 ∧ ∀ y ∈ H, s.val y = 0

theorem detector_of_rationalAnnihilators (P : AbelianVariety ℚ) (K : Type)
    [Field K] [CharZero K] (ann : rationalAnnihilators P K) : ganzDetector P K := by
  letI := baseTopology P K
  letI := base_points_noetherian P K
  intro z hnd
  let x := P.extend K z
  let tr := base_translate P K
  let inv := base_neg P K
  let H := pointClosure (AddSubgroup.zmultiples x) tr inv
  let B := componentIn H tr inv
  have hp : B ≠ ⊤ := by
    intro eq
    apply hnd
    apply (pointClosure_eq_top_iff _ tr inv).mp
    have hle : B ≤ H := by
      rintro y ⟨w,_,rfl⟩
      exact w.property
    exact top_unique (eq ▸ hle)
  have hs : ∀ σ : K ≃ₐ[ℚ] K, ∀ y ∈ B, σ • y ∈ B := by
    intro σ
    let u : P.pointsOver K ≃+ P.pointsOver K :=
      { toFun := fun y => σ • y
        invFun := fun y => σ⁻¹ • y
        left_inv := fun y => inv_smul_smul σ y
        right_inv := fun y => smul_inv_smul σ y
        map_add' := fun y w => smul_add σ y w }
    exact component_zmultiples_stable tr inv x u (base_galois_continuous P K σ)
      (smul_extendPoints (E := P.variety) σ z)
  obtain ⟨hcl,hconn⟩ := closed_connected_component (AddSubgroup.zmultiples x) tr inv
  obtain ⟨s,hs₀,hkill⟩ := ann B hcl hconn hs hp
  have hsub : B.subtype.range = B := by ext y; simp
  obtain ⟨a,y,ha,hy,_⟩ := component_dense_multiple tr inv x B.subtype Subtype.val_injective
    hcl.isClosedEmbedding_subtypeVal.isClosedMap hsub
  refine ⟨s,hs₀,a,ha,?_⟩
  change a • s.val x = 0
  rw [← map_nsmul, ← hy]
  exact hkill _ y.property

/-- The one rational power used by the rank argument suffices. -/
theorem waldschmidt_one_power (p : ℕ) [Fact p.Prime]
    (main : allPlacesAbelianLogarithm)
    (A : AbelianVariety ℚ) (simple : simpleOnGeometricSubgroups A (AlgebraicClosure ℚ))
    [Module.Finite ℤ A.points] (P : AbelianVariety ℚ)
    (π : powerIndex A (AlgebraicClosure ℚ) → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
    (h : IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) P.variety π))
    (detect : ganzDetector P (AlgebraicClosure ℚ)) : waldschmidtAllSubgroups p A := by
  obtain ⟨n,D,hD⟩ := A.exists_goodParameters
  letI := complexPadicAlgebra p
  obtain ⟨exp,he,he0,hadd,hparam,hreg⟩ :=
    VectorExtension.local_exp p ℚ_[p] A.trivialExtension D (A.trivial_goodParameters D hD)
  obtain ⟨log,V,hlog,hv,hinv,ho,hp,hrest⟩ :=
    position_exp_of_allPlaces p main (complexPadic_dense p) A
      (powerBaseObject P) simple P π h (powerBaseIso P) (powerBaseIso_snd P)
      (powerBaseMultiplicative P) detect D hD exp he he0
      hadd (padicValues_injective A p D hD) hreg hparam
  refine ⟨n,D,hD,exp,hparam,log,V,hlog,hv,hinv,ho,?_,hp,?_,hrest⟩
  · letI := ambientAbelian ℚ_[p] A
    letI : CompactSpace (A.pointsOver ℚ_[p]) := proper_fieldPoints_compact A.variety ℚ_[p]
    exact rational_parameter_limit p A D log V hv exp hinv (padicValues A p D)
      (fun x _ => padicValues_extend A p D x) hparam
      ((congrArg (padicValues A p D) he0).trans (padicValues_zero A p D hD))
  · intro Γ U
    simpa only [Fintype.card_fin] using generalPosition_quotient p A log hp Γ U

theorem waldschmidt_of_rationalAnnihilators (main : allPlacesAbelianLogarithm)
    (A : AbelianVariety ℚ) (simple : simpleOnGeometricSubgroups A (AlgebraicClosure ℚ))
    [Module.Finite ℤ A.points]
    (ann : ∀ (P : AbelianVariety ℚ)
      (π : powerIndex A (AlgebraicClosure ℚ) → (P.variety ⟶ A.variety)),
      (∀ i, IsMonHom (π i)) →
      IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) P.variety π) →
      rationalAnnihilators P (AlgebraicClosure ℚ)) :
    ∀ p : ℕ, ∀ [Fact p.Prime], waldschmidtAllSubgroups p A := by
  obtain ⟨P,π,hπ,⟨h⟩⟩ := existsAbelianPower A (powerIndex A (AlgebraicClosure ℚ))
  have detect := detector_of_rationalAnnihilators P _ (ann P π hπ h)
  intro p _
  exact waldschmidt_one_power p main A simple P π h detect

#print axioms waldschmidt_one_power
#print axioms waldschmidt_of_rationalAnnihilators
end
end Q484.Rank

