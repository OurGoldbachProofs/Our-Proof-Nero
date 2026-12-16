import Q484.Rank.WaldschmidtRegular
import Q484.Rank.PositionProjection

namespace Q484.Rank
open Filter Topology Module Q484.Geometry TopologicalSpace CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj TensorProduct
noncomputable section
attribute [local instance] AbelianVariety.ambientTopology

/-- The local analytic dimension assertion of §11, conditional on the
all-places theorem and the indicated geometric and local chart data. -/
theorem position_regular_of_allPlaces (p : ℕ) [Fact p.Prime]
    {K E : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField E] [CharZero E] [NormedAlgebra ℚ_[p] E]
    [CompleteSpace E] [IsAlgClosed E] [Algebra K E]
    (main : allPlacesAbelianLogarithm) (hd : Dense {z : E | IsAlgebraic ℚ_[p] z})
    (A : AbelianVariety ℚ) (B : AbelianVariety K)
    {ρ : Type} [Fintype ρ] [DecidableEq ρ]
    (simple : simpleOnGeometricSubgroups A K) [Module.Finite ℤ A.points]
    (log : A.pointsOver ℚ_[p] →+ (ρ → ℚ_[p])) (hlog : Continuous log)
    (V : AddSubgroup (A.pointsOver ℚ_[p])) (hv : IsOpen (V : Set (A.pointsOver ℚ_[p])))
    (exp : (ρ → ℚ_[p]) → A.pointsOver ℚ_[p]) (hinv : ∀ y ∈ V, exp (log y) = y)
    (ho : IsOpen (log '' (V : Set (A.pointsOver ℚ_[p]))))
    (hreg : ∀ C : A.parameters ρ, DifferentiableAt ℚ_[p] (padicValues A p C ∘ exp) 0)
    (P : AbelianVariety ℚ)
    (π : powerIndex A K → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
    (h : IsLimit (Fan.mk (f := fun _ : powerIndex A K => A.variety) P.variety π))
    (biso : B.variety.left ≅ pullback P.variety.hom (fieldSpecMap ℚ K))
    (hebase : biso.hom ≫ pullback.snd _ _ = B.variety.hom)
    (hm : powerMultiplicative P K B biso hebase)
    (hg : ganzDetector P K)
    (D : A.parameters ρ) (hD : A.goodParameters D)
    (d : (ρ → ℚ_[p]) → A.pointsOver ℚ_[p])
    (hchart : ∀ x ∈ V, d (padicValues A p D x) = x)
    (hparam : HasFDerivAt (padicValues A p D ∘ exp)
      (ContinuousLinearMap.id ℚ_[p] (ρ → ℚ_[p])) 0)
    (he : ContinuousOn exp (log '' (V : Set (A.pointsOver ℚ_[p]))))
    (ha : AnalyticOnNhd ℚ_[p] (log ∘ d) (padicValues A p D '' (V : Set (A.pointsOver ℚ_[p]))))
    (hb : AnalyticOnNhd ℚ_[p] (padicValues A p D ∘ exp) (log '' (V : Set (A.pointsOver ℚ_[p]))))
    : generalPosition p A log := by
  letI := ambientAbelian ℚ_[p] A
  letI : CompactSpace (A.pointsOver ℚ_[p]) := proper_fieldPoints_compact A.variety ℚ_[p]
  have hmem : (0 : ρ → ℚ_[p]) ∈ log '' (V : Set (A.pointsOver ℚ_[p])) :=
    ⟨0, V.zero_mem, map_zero log⟩
  have he0 := he.continuousAt (ho.mem_nhds hmem)
  have h0 : exp 0 = 0 := (congrArg exp (map_zero log).symm).trans (hinv 0 V.zero_mem)
  have hr : ∀ᶠ v in 𝓝 0, log (exp v) = v := by
    filter_upwards [ho.mem_nhds hmem] with v hv'
    obtain ⟨y, hy, rfl⟩ := hv'
    rw [hinv y hy]
  have hc := (hb 0 hmem).hasStrictFDerivAt
  rw [hparam.fderiv] at hc
  obtain ⟨t, ht⟩ := coordinateDerivativeRing p K A D hD log hlog V hv exp hinv hr he0 h0 hc
    (expGerm_represent A p exp he0 h0 hreg)
  letI : FiniteDimensional ℚ (lieSpace P.variety P.origin) := powerFiniteLie A P π h D hD
  obtain ⟨T, hT⟩ := Q484.Spread.tangent_equiv (X := P.variety) (Y := B.variety)
    (e := P.origin) (d := B.origin) (biso.hom ≫ pullback.fst _ _)
    (power_iso_origin P K B biso hebase hm) (power_iso_pullback P K B biso hebase)
  let sel := Fintype.equivFin (powerIndex A K × ρ)
  have hadd := powerBaseEquiv_add P K B biso hebase hm
  let C := powerParameters A P K B π h biso hebase hadd D sel
  have hC := powerParameters_good A P K B π h biso hebase hadd D sel hD
    (powerLieEquiv A P K B π h T) (powerLieEquiv_eval A P K B π h biso hebase hadd T hT)
  obtain ⟨f, hn, _⟩ := main K p E hd B _ C hC
  let b := powerCoordinates A P K B π h biso hebase hadd
  refine ganz_projection_position_of_allPlaces p main hd A B
    (base_finite_kernel A K simple) t log hlog
    (integral_chart_hfun p A t log V hv exp hinv (chosenEnd A K ℚ_[p])
      (chosenEnd_extend A K ℚ_[p]) ht) b ?_ C hC f hn sel
    (local_power_log_coords p A B D log
      (rational_parameter_limit p A D log V hv exp hinv (padicValues A p D)
        (fun x _ => padicValues_extend A p D x) hparam
        ((congrArg (padicValues A p D) h0).trans (padicValues_zero A p D hD)))
      b C f hn sel V hv ?_)
  · intro v
    dsimp only
    intro hnd
    obtain ⟨z, hz'⟩ := power_rational_tuple A P K π h v
    have hnz : letI := baseTopology P K
               ¬ Dense (AddSubgroup.zmultiples (P.extend K z) : Set (P.pointsOver K)) :=
      fun hdz => hnd (power_dense_of_base A P K B π h biso hebase hadd v z hz' hdz)
    have row := ganz_detect_row A P K π h hg z hnz
    rw [hz'] at row
    exact row
  · intro v hv' k
    exact power_parameter_match A P K B π h biso hebase hadd D sel p E v
      (fun i => support_of_padic_injective A p D V d hD hchart (v i) (hv' i)) k

end
end Q484.Rank
