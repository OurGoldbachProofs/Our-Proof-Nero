import Q484.Rank.WaldschmidtGeometry
import Q484.Rank.PowerAdd
import Q484.Rank.GanzDetector
import Q484.Rank.PowerDense
import Q484.Rank.GanzProjection

namespace Q484.Rank
open Module Q484.Geometry TopologicalSpace CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
noncomputable section

/-- The local analytic dimension assertion of §11, conditional on the
all-places theorem and the indicated geometric and local chart data. -/
theorem waldschmidt_ganz_of_allPlaces (p : ℕ) [Fact p.Prime]
    {K E : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField E] [CharZero E] [NormedAlgebra ℚ_[p] E]
    [CompleteSpace E] [IsAlgClosed E] [Algebra K E]
    (main : allPlacesAbelianLogarithm) (hd : Dense {z : E | IsAlgebraic ℚ_[p] z})
    (A : AbelianVariety ℚ) (B : AbelianVariety K)
    {ρ : Type} [Fintype ρ] [DecidableEq ρ]
    (simple : simpleOnGeometricSubgroups A K) [Module.Finite ℤ A.points]
    [TopologicalSpace (A.pointsOver ℚ_[p])] [IsTopologicalAddGroup (A.pointsOver ℚ_[p])]
    [CompactSpace (A.pointsOver ℚ_[p])]
    (t : endRing A K →+* Module.End ℚ (ρ → ℚ))
    (log : A.pointsOver ℚ_[p] →+ (ρ → ℚ_[p])) (hlog : Continuous log)
    (V : AddSubgroup (A.pointsOver ℚ_[p])) (hv : IsOpen (V : Set (A.pointsOver ℚ_[p])))
    (exp : (ρ → ℚ_[p]) → A.pointsOver ℚ_[p]) (hinv : ∀ y ∈ V, exp (log y) = y)
    (hderiv : ∀ s : endRing A K, HasFDerivAt (fun v => log (chosenEnd A K ℚ_[p] s (exp v)))
      (LinearMap.toContinuousLinearMap (tangentExtension ℚ_[p] t (rationalTensor _ s))) 0)
    (P : AbelianVariety ℚ)
    (π : powerIndex A K → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
    (h : IsLimit (Fan.mk (f := fun _ : powerIndex A K => A.variety) P.variety π))
    (biso : B.variety.left ≅ pullback P.variety.hom (fieldSpecMap ℚ K))
    (hebase : biso.hom ≫ pullback.snd _ _ = B.variety.hom)
    (hm : powerMultiplicative P K B biso hebase)
    (hg : ganzDetector P K)
    {g : ℕ} (C : B.parameters (Fin g)) (hc : B.goodParameters C)
    (sel : (powerIndex A K) × ρ ≃ Fin g)
    (D : A.parameters ρ) (hD : A.goodParameters D)
    (c : A.pointsOver ℚ_[p] → (ρ → ℚ_[p])) (d : (ρ → ℚ_[p]) → A.pointsOver ℚ_[p])
    (hchart : ∀ x ∈ V, d (c x) = x)
    (hreg : ∀ x : A.points, A.extend ℚ_[p] x ∈ V →
      c (A.extend ℚ_[p] x) = A.parameterValues (L := ℚ_[p]) D x)
    (hparam : HasFDerivAt (c ∘ exp) (ContinuousLinearMap.id ℚ_[p] (ρ → ℚ_[p])) 0)
    (hz : c (exp 0) = 0)
    (he : ContinuousOn exp (log '' (V : Set (A.pointsOver ℚ_[p]))))
    (ha : AnalyticOnNhd ℚ_[p] (log ∘ d) (c '' (V : Set (A.pointsOver ℚ_[p]))))
    (hb : AnalyticOnNhd ℚ_[p] (c ∘ exp) (log '' (V : Set (A.pointsOver ℚ_[p]))))
    (W : AddSubgroup (A.pointsOver ℚ_[p])) (hW : IsOpen (W : Set (A.pointsOver ℚ_[p])))
    (hmatch : ∀ v : (powerIndex A K) → A.points, (∀ j, A.extend ℚ_[p] (v j) ∈ W) →
      ∀ i : (powerIndex A K) × ρ, B.parameterValues (L := E) C
        ((powerCoordinates A P K B π h biso hebase (powerBaseEquiv_add P K B biso hebase hm)).symm (fun j => A.extend K (v j))) (sel i) =
        algebraMap ℚ_[p] E (A.parameterValues (L := ℚ_[p]) D (v i.1) i.2))
    (Γ : AddSubgroup A.points) :
    let Z := closure (Γ.map (A.extend ℚ_[p]) : Set (A.pointsOver ℚ_[p])) ∩
      (V : Set (A.pointsOver ℚ_[p]))
    ∃ S : Submodule ℚ_[p] (ρ → ℚ_[p]),
      finrank ℚ_[p] S = min (finrank ℚ (lieSpace A.variety A.origin)) (finrank ℤ Γ) ∧
      ∃ O : Set S, IsOpen O ∧ ∃ e : Z ≃ₜ O,
      (∀ x : Z, (e x).val.val = log x) ∧
      (∀ y : O, (e.symm y).val = exp y.val.val) ∧
      (∃ f : (ρ → ℚ_[p]) → S, AnalyticOnNhd ℚ_[p] f (c '' (V : Set (A.pointsOver ℚ_[p]))) ∧
        ∀ x : Z, f (c x) = (e x).val) ∧
      (∃ g : S → (ρ → ℚ_[p]), AnalyticOnNhd ℚ_[p] g O ∧ ∀ y : O, g y.val = c (e.symm y)) := by
  let Z := closure (Γ.map (A.extend ℚ_[p]) : Set (A.pointsOver ℚ_[p])) ∩
    (V : Set (A.pointsOver ℚ_[p]))
  refine analytic_image p Z (V : Set (A.pointsOver ℚ_[p])) Set.inter_subset_right
    log exp hlog he hinv c d hchart ha hb _ ?_
  rw [← card_eq_lie_finrank A D hD]
  obtain ⟨f, hn, _⟩ := main K p E hd B g C hc
  let b := powerCoordinates A P K B π h biso hebase (powerBaseEquiv_add P K B biso hebase hm)
  refine ganz_projection_chart_of_allPlaces p main hd A B
    (base_finite_kernel A K simple) t log hlog
    (integral_chart_hfun p A t log V hv exp hinv (chosenEnd A K ℚ_[p])
      (chosenEnd_extend A K ℚ_[p]) hderiv) b ?_ C hc f hn sel
    (local_power_log_coords p A B D log
      (rational_parameter_limit p A D log V hv exp hinv c hreg hparam hz)
      b C f hn sel W hW hmatch) Γ V hv
  intro v
  dsimp only
  intro hnd
  obtain ⟨z, hz'⟩ := power_rational_tuple A P K π h v
  have hnz : letI := baseTopology P K
             ¬ Dense (AddSubgroup.zmultiples (P.extend K z) : Set (P.pointsOver K)) :=
    fun hdz => hnd (power_dense_of_base A P K B π h biso hebase
      (powerBaseEquiv_add P K B biso hebase hm) v z hz' hdz)
  have hr := ganz_detect_row A P K π h hg z hnz
  rw [hz'] at hr
  exact hr

end
end Q484.Rank


