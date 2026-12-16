import Q484.Spread.Count
import Q484.Rank.WaldschmidtDescent
import Q484.Rank.DoubleReduced
import Q484.Rank.OverSmooth
import Q484.Rank.PolarRealization
import Q484.Rank.PowerInclusion
import Q484.Rank.PowerRegular

namespace Q484.Rank
open Module Q484.Geometry TopologicalSpace CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
noncomputable section

/-- The local analytic dimension assertion of §11, conditional on the
all-places theorem and the indicated geometric and local chart data. -/
theorem waldschmidt_polar_of_allPlaces (p : ℕ) [Fact p.Prime]
    {K E : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField E] [CharZero E] [NormedAlgebra ℚ_[p] E]
    [CompleteSpace E] [IsAlgClosed E] [Algebra K E]
    (main : allPlacesAbelianLogarithm) (hd : Dense {z : E | IsAlgebraic ℚ_[p] z})
    (A : AbelianVariety ℚ) (B : AbelianVariety K)
    {ρ : Type} [Fintype ρ] [DecidableEq ρ]
    (hmilne : A.MilneFiniteFlat)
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

    (C₀ D₀ : AddSubgroup (powerIndex A K → A.pointsOver K) → AbelianVariety K)
    (hpolar : let b := powerCoordinates A P K B π h biso hebase
                (powerBaseEquiv_add P K B biso hebase hm)
              letI := powerTopology B b
              ∀ H : AddSubgroup (powerIndex A K → A.pointsOver K),
              IsClosed (H : Set (powerIndex A K → A.pointsOver K)) →
              IsConnected (H : Set (powerIndex A K → A.pointsOver K)) → H ≠ ⊤ →
              ∃ (r : (C₀ H).points ≃+ H) (i : (C₀ H).variety ⟶ B.variety)
                (_ : IsMonHom i) (φ : B.variety ⟶ (D₀ H).variety),
                IsMonHom φ ∧ (∀ x : (C₀ H).points,
                  b (Additive.ofMul (x.toMul ≫ i)) = H.subtype (r x)) ∧
                IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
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
  letI : IsAlgClosure ℚ K := ⟨inferInstance, inferInstance⟩
  letI : Countable K := by
    let R (q : Polynomial ℚ) := {x : K | x ∈ q.aroots K}
    have hc : (⋃ q, R q).Countable := Set.countable_iUnion fun q =>
      (Multiset.finite_toSet (q.aroots K)).countable
    apply Set.countable_univ_iff.mp
    apply hc.mono
    intro x _
    obtain ⟨q, hq, hx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x
    exact Set.mem_iUnion.mpr ⟨q, Polynomial.mem_aroots.mpr ⟨hq, hx⟩⟩
  letI := Q484.Spread.geometric_countable A K
  letI := over_smooth A.variety A.variety
  refine waldschmidt_descent_of_allPlaces p main hd A B hmilne simple
    t log hlog V hv exp hinv hderiv P π h biso hebase hm
    (doubleBase_reduced A K) (fun H => (D₀ H).points) ?_
    C hc sel D hD c d hchart hreg hparam hz he ha hb W hW hmatch Γ
  intro H hcl hcon hp
  obtain ⟨r, i, hi, φ, hφ, hr, hfin, hsur, het⟩ := hpolar H hcl hcon hp
  let b := powerCoordinates A P K B π h biso hebase (powerBaseEquiv_add P K B biso hebase hm)
  obtain ⟨ψ, hs, hf, hreal⟩ := polar_realization B (C₀ H) (D₀ H) b H r i hr φ
  refine ⟨ψ, hs, hf, ?_⟩
  intro n _ u hu k j
  obtain ⟨f, hcoord⟩ := hreal n u hu
  exact regular_component A P K B π h biso hebase (powerBaseEquiv_add P K B biso hebase hm)
    (H.subtype.comp (u.comp ψ)) f hcoord k j
    (power_inclusion A P K B π h biso hebase (powerBaseEquiv_add P K B biso hebase hm) j)

end
end Q484.Rank



