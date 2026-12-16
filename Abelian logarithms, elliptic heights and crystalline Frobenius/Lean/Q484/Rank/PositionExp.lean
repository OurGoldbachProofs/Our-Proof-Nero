import Q484.Rank.WaldschmidtDimension
import Q484.Rank.PositionRegular
import Q484.Rank.ChartSpan

namespace Q484.Rank
open Filter Topology Module Q484.Geometry TopologicalSpace CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj TensorProduct
noncomputable section
attribute [local instance] AbelianVariety.ambientTopology

/-- The local analytic dimension assertion of §11, conditional on the
all-places theorem and the indicated geometric and local chart data. -/
theorem position_exp_of_allPlaces (p : ℕ) [Fact p.Prime]
    {K E : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField E] [CharZero E] [NormedAlgebra ℚ_[p] E]
    [CompleteSpace E] [IsAlgClosed E] [Algebra K E]
    (main : allPlacesAbelianLogarithm) (hd : Dense {z : E | IsAlgebraic ℚ_[p] z})
    (A : AbelianVariety ℚ) (B : AbelianVariety K)
    {ρ : Type} [Fintype ρ] [DecidableEq ρ]
    (simple : simpleOnGeometricSubgroups A K) [Module.Finite ℤ A.points]
    (P : AbelianVariety ℚ)
    (π : powerIndex A K → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
    (h : IsLimit (Fan.mk (f := fun _ : powerIndex A K => A.variety) P.variety π))
    (biso : B.variety.left ≅ pullback P.variety.hom (fieldSpecMap ℚ K))
    (hebase : biso.hom ≫ pullback.snd _ _ = B.variety.hom)
    (hm : powerMultiplicative P K B biso hebase)
    (hg : ganzDetector P K)
    (D : A.parameters ρ) (hD : A.goodParameters D)
    (exp : (ρ → ℚ_[p]) → A.pointsOver ℚ_[p])
    (he : ContinuousAt exp 0) (he0 : exp 0 = 0)
    (hadd : ∀ᶠ z in 𝓝 (0 : (ρ → ℚ_[p]) × (ρ → ℚ_[p])), exp (z.1 + z.2) = exp z.1 + exp z.2)
    (hi : ∃ U ∈ 𝓝 (0 : A.pointsOver ℚ_[p]), Set.InjOn (padicValues A p D) U)
    (hreg : ∀ C : A.parameters ρ, AnalyticAt ℚ_[p] (padicValues A p C ∘ exp) 0)
    (hparam : HasFDerivAt (padicValues A p D ∘ exp)
      (ContinuousLinearMap.id ℚ_[p] (ρ → ℚ_[p])) 0) :
    ∃ (log : A.pointsOver ℚ_[p] →+ (ρ → ℚ_[p])) (V : AddSubgroup (A.pointsOver ℚ_[p])),
      Continuous log ∧ IsOpen (V : Set (A.pointsOver ℚ_[p])) ∧
      (∀ y ∈ V, exp (log y) = y) ∧ IsOpen (log '' (V : Set (A.pointsOver ℚ_[p]))) ∧
      generalPosition p A log ∧ ∀ Γ : AddSubgroup A.points,
    let Z := closure (Γ.map (A.extend ℚ_[p]) : Set (A.pointsOver ℚ_[p])) ∩
      (V : Set (A.pointsOver ℚ_[p]))
    ∃ S : Submodule ℚ_[p] (ρ → ℚ_[p]),
      S = Submodule.span ℚ_[p] (Set.range (fun x : Γ => log (A.extend ℚ_[p] x.val))) ∧
      finrank ℚ_[p] S = min (finrank ℚ (lieSpace A.variety A.origin)) (finrank ℤ Γ) ∧
      ∃ O : Set S, IsOpen O ∧ ∃ e : Z ≃ₜ O,
      (∀ x : Z, (e x).val.val = log x) ∧
      (∀ y : O, (e.symm y).val = exp y.val.val) ∧
      (∃ f : (ρ → ℚ_[p]) → S, AnalyticOnNhd ℚ_[p] f (padicValues A p D '' (V : Set (A.pointsOver ℚ_[p]))) ∧
        ∀ x : Z, f (padicValues A p D x) = (e x).val) ∧
      (∃ g : S → (ρ → ℚ_[p]), AnalyticOnNhd ℚ_[p] g O ∧ ∀ y : O, g y.val = padicValues A p D (e.symm y)) := by
  letI := ambientAbelian ℚ_[p] A
  letI : CompactSpace (A.pointsOver ℚ_[p]) := proper_fieldPoints_compact A.variety ℚ_[p]
  have hec : ∀ᶠ v in 𝓝 0, ContinuousAt exp v := by
    have ha := hadd
    change ∀ᶠ z in 𝓝 ((0 : ρ → ℚ_[p]), (0 : ρ → ℚ_[p])), _ at ha
    rw [nhds_prod_eq] at ha
    obtain ⟨X,hX,Y,hY,hXY⟩ := Filter.mem_prod_iff.mp ha
    have hU := inter_mem hX hY
    filter_upwards [hU] with x hx
    exact continuousAt_of_local_add exp he he0 hU
      (fun y hy z hz => hXY (show (y,z) ∈ X ×ˢ Y from ⟨hy.1,hz.2⟩)) x hx
  obtain ⟨log,V,d,hlog,hv,hinv,ho,hchart,he',ha,hb⟩ := log_of_local_exp
    (padicValues A p D) exp (padicValues_continuousAt_zero A p D)
    (padicValues_zero A p D hD) hi he he0 hec hadd (hreg D) hparam
  refine ⟨log,V,hlog,hv,hinv,ho,position_regular_of_allPlaces p main hd A B simple
    log hlog V hv exp hinv ho (fun C => (hreg C).differentiableAt) P π h biso hebase hm hg
    D hD d hchart hparam he' ha hb,?_⟩
  intro Γ
  obtain ⟨S,hS,O,hO,e,heq,rest⟩ := waldschmidt_regular_of_allPlaces p main hd A B simple
    log hlog V hv exp hinv ho (fun C => (hreg C).differentiableAt) P π h biso hebase hm hg
    D hD d hchart hparam he' ha hb Γ
  exact ⟨S,chartSpan ℚ_[p] Γ (A.extend ℚ_[p]) log hlog V hv S O hO e heq,hS,O,hO,e,heq,rest⟩

end
end Q484.Rank
