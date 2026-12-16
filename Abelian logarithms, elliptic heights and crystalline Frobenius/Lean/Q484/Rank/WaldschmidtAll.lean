import Q484.Rank.WaldschmidtNormalized
import Q484.Rank.WaldschmidtQuotient
import Q484.Rank.WaldschmidtPosition
import Q484.Rank.PositionExp
namespace Q484.Rank
open Module Q484.Geometry CategoryTheory CategoryTheory.Limits
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] AbelianVariety.ambientTopology

/-- A single normalized logarithmic chart works simultaneously for every
subgroup. Its domain and coordinates are independent of the subgroup. -/
def waldschmidtAllSubgroups (p : ℕ) [Fact p.Prime] (A : AbelianVariety ℚ) : Prop :=
  ∃ (n : ℕ) (D : A.parameters (Fin n)), A.goodParameters D ∧
    ∃ exp : (Fin n → ℚ_[p]) → A.pointsOver ℚ_[p],
      HasFDerivAt (padicValues A p D ∘ exp) (ContinuousLinearMap.id ℚ_[p] (Fin n → ℚ_[p])) 0 ∧
    ∃ (log : A.pointsOver ℚ_[p] →+ (Fin n → ℚ_[p])) (V : AddSubgroup (A.pointsOver ℚ_[p])),
      Continuous log ∧ IsOpen (V : Set (A.pointsOver ℚ_[p])) ∧
      (∀ y ∈ V, exp (log y) = y) ∧ IsOpen (log '' (V : Set (A.pointsOver ℚ_[p]))) ∧
      A.normalizedLog p D (log.comp (A.extend ℚ_[p])) ∧
      generalPosition p A log ∧
      (∀ (Γ : AddSubgroup A.points) (U : Submodule ℚ (Fin n → ℚ)),
        finrank ℚ_[p] ((Submodule.span ℚ_[p] (Set.range (fun x : Γ =>
          log (A.extend ℚ_[p] x.val)))).map (rationalSubspace ℚ_[p] U).mkQ) =
          min (finrank ℤ Γ) (n - finrank ℚ U)) ∧
      ∀ Γ : AddSubgroup A.points,
    let Z := closure (Γ.map (A.extend ℚ_[p]) : Set (A.pointsOver ℚ_[p])) ∩
      (V : Set (A.pointsOver ℚ_[p]))
    ∃ S : Submodule ℚ_[p] (Fin n → ℚ_[p]),
      S = Submodule.span ℚ_[p] (Set.range (fun x : Γ => log (A.extend ℚ_[p] x.val))) ∧
      finrank ℚ_[p] S = min (finrank ℚ (lieSpace A.variety A.origin)) (finrank ℤ Γ) ∧
      ∃ O : Set S, IsOpen O ∧ ∃ e : Z ≃ₜ O,
      (∀ x : Z, (e x).val.val = log x) ∧
      (∀ y : O, (e.symm y).val = exp y.val.val) ∧
      (∃ f : (Fin n → ℚ_[p]) → S, AnalyticOnNhd ℚ_[p] f (padicValues A p D '' (V : Set (A.pointsOver ℚ_[p]))) ∧
        ∀ x : Z, f (padicValues A p D x) = (e x).val) ∧
      (∃ g : S → (Fin n → ℚ_[p]), AnalyticOnNhd ℚ_[p] g O ∧ ∀ y : O, g y.val = padicValues A p D (e.symm y))

/-- Corollary 1.2. The geometric point definition of rational simplicity is
in BaseSimple. The two external inputs to this reduction are the kernel
intersection form of Ganz, §3.1, pp. 12–13, and finite generation of the
Mordell–Weil group, Milne (1986), Remark 20.11, p. 149. -/
theorem waldschmidt_all_subgroups (p : ℕ) [Fact p.Prime]
    (main : allPlacesAbelianLogarithm)
    (ganz : ∀ P : AbelianVariety ℚ, ganzKernelIntersection P (AlgebraicClosure ℚ))
    (A : AbelianVariety ℚ) (simple : simpleOnGeometricSubgroups A (AlgebraicClosure ℚ))
    [Module.Finite ℤ A.points] : waldschmidtAllSubgroups p A := by
  obtain ⟨n,D,hD,exp,hparam,log,V,hlog,hv,hinv,ho,hn,hp,hrest⟩ :=
    waldschmidt_normalized_of_allPlaces p main ganz A simple
  refine ⟨n,D,hD,exp,hparam,log,V,hlog,hv,hinv,ho,hn,hp,?_,hrest⟩
  intro Γ U
  simpa only [Fintype.card_fin] using generalPosition_quotient p A log hp Γ U

end
end Q484.Rank
