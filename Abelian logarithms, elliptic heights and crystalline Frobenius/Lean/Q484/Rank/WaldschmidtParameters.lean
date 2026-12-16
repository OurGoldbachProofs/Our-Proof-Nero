import Q484.Rank.WaldschmidtGanz
import Q484.Rank.PowerGood
import Q484.Rank.PadicValues

namespace Q484.Rank
open Module Q484.Geometry TopologicalSpace CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj TensorProduct
noncomputable section

/-- The local analytic dimension assertion of §11, conditional on the
all-places theorem and the indicated geometric and local chart data. -/
theorem waldschmidt_parameters_of_allPlaces (p : ℕ) [Fact p.Prime]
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
    (T : (powerIndex A K → K ⊗[ℚ] lieSpace A.variety A.origin) ≃ₗ[K] lieSpace B.variety B.origin)
    (hT : ∀ (v : powerIndex A K → lieSpace A.variety A.origin) (i : powerIndex A K)
      (a : Lie.localRing A.variety A.origin),
      Lie.eval B.variety B.origin (T (fun j => 1 ⊗ₜ[ℚ] v j))
        (Q484.Spread.localPull (X := A.variety) (Y := B.variety) (e := A.origin) (d := B.origin)
          (powerCoordinateMap A P K B π biso i) (powerCoordinateMap_zero A P K B π h biso hebase
            (powerBaseEquiv_add P K B biso hebase hm) i) a) =
        algebraMap ℚ K (Lie.eval A.variety A.origin (v i) a))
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
  let sel := Fintype.equivFin (powerIndex A K × ρ)
  have hadd := powerBaseEquiv_add P K B biso hebase hm
  have hzero : exp 0 = 0 := (congrArg exp (map_zero log).symm).trans (hinv 0 V.zero_mem)
  refine waldschmidt_ganz_of_allPlaces p main hd A B simple t log hlog V hv exp hinv
    hderiv P π h biso hebase hm hg (powerParameters A P K B π h biso hebase hadd D sel)
    (powerParameters_good A P K B π h biso hebase hadd D sel hD T hT) sel D hD
    (padicValues A p D) d hchart (fun x _ => padicValues_extend A p D x) hparam
    ((congrArg (padicValues A p D) hzero).trans (padicValues_zero A p D hD)) he ha hb V hv ?_ Γ
  intro v hv' k
  exact power_parameter_match A P K B π h biso hebase hadd D sel p E v
    (fun i => support_of_padic_injective A p D V d hD hchart (v i) (hv' i)) k

end
end Q484.Rank


