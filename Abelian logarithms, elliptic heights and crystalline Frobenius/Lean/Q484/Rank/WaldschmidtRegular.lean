import Q484.Rank.WaldschmidtTangent
import Q484.Rank.CoordinateDerivativeRing
import Q484.Rank.GermRepresent

namespace Q484.Rank
open Filter Topology Module Q484.Geometry TopologicalSpace CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj TensorProduct
noncomputable section
attribute [local instance] AbelianVariety.ambientTopology

/-- The local analytic dimension assertion of §11, conditional on the
all-places theorem and the indicated geometric and local chart data. -/
theorem waldschmidt_regular_of_allPlaces (p : ℕ) [Fact p.Prime]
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
    (Γ : AddSubgroup A.points) :
    let Z := closure (Γ.map (A.extend ℚ_[p]) : Set (A.pointsOver ℚ_[p])) ∩
      (V : Set (A.pointsOver ℚ_[p]))
    ∃ S : Submodule ℚ_[p] (ρ → ℚ_[p]),
      finrank ℚ_[p] S = min (finrank ℚ (lieSpace A.variety A.origin)) (finrank ℤ Γ) ∧
      ∃ O : Set S, IsOpen O ∧ ∃ e : Z ≃ₜ O,
      (∀ x : Z, (e x).val.val = log x) ∧
      (∀ y : O, (e.symm y).val = exp y.val.val) ∧
      (∃ f : (ρ → ℚ_[p]) → S, AnalyticOnNhd ℚ_[p] f (padicValues A p D '' (V : Set (A.pointsOver ℚ_[p]))) ∧
        ∀ x : Z, f (padicValues A p D x) = (e x).val) ∧
      (∃ g : S → (ρ → ℚ_[p]), AnalyticOnNhd ℚ_[p] g O ∧ ∀ y : O, g y.val = padicValues A p D (e.symm y)) := by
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
  exact waldschmidt_tangent_of_allPlaces p main hd A B simple t log hlog V hv exp hinv
    ht P π h biso hebase hm hg D hD d hchart hparam he ha hb Γ

end
end Q484.Rank

