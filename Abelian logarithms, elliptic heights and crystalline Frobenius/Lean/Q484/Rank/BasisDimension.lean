import Q484.Rank.BasisStructural
import Q484.Rank.PositionExp

namespace Q484.Rank
open Filter Topology Module Q484.Geometry TopologicalSpace CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj TensorProduct
noncomputable section
attribute [local instance] AbelianVariety.ambientTopology

variable (A : AbelianVariety ℚ) {n : ℕ}
  (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin)) (p : ℕ) [Fact p.Prime]

/-- One local analytic chart for the closures of all finitely generated subgroups,
in the prescribed rational tangent basis. -/
def basisDimension : Prop :=
  ∃ (D : A.parameters (Fin n)), A.goodParameters D ∧
    ∃ exp : (Fin n → ℚ_[p]) → A.pointsOver ℚ_[p],
      HasFDerivAt (padicValues A p D ∘ exp) (ContinuousLinearMap.id ℚ_[p] (Fin n → ℚ_[p])) 0 ∧
    ∃ (log : A.pointsOver ℚ_[p] →+ (Fin n → ℚ_[p])) (V : AddSubgroup (A.pointsOver ℚ_[p])),
      Continuous log ∧ IsOpen (V : Set (A.pointsOver ℚ_[p])) ∧
      (∀ y ∈ V, exp (log y) = y) ∧ IsOpen (log '' (V : Set (A.pointsOver ℚ_[p]))) ∧
      log.comp (A.extend ℚ_[p]) = A.basisLog b p ℚ_[p] ∧
      ∀ {J : Type} [Fintype J] (x : J → A.points),
    let Γ := AddSubgroup.closure (Set.range x)
    let Z := closure (Γ.map (A.extend ℚ_[p]) : Set (A.pointsOver ℚ_[p])) ∩
      (V : Set (A.pointsOver ℚ_[p]))
    ∃ S : Submodule ℚ_[p] (Fin n → ℚ_[p]),
      finrank ℚ_[p] S = (basisLogMatrix A b p x).rank ∧
      ∃ O : Set S, IsOpen O ∧ ∃ e : Z ≃ₜ O,
      (∀ x : Z, (e x).val.val = log x) ∧
      (∀ y : O, (e.symm y).val = exp y.val.val) ∧
      (∃ f : (Fin n → ℚ_[p]) → S, AnalyticOnNhd ℚ_[p] f (padicValues A p D '' (V : Set (A.pointsOver ℚ_[p]))) ∧
        ∀ x : Z, f (padicValues A p D x) = (e x).val) ∧
      (∃ g : S → (Fin n → ℚ_[p]), AnalyticOnNhd ℚ_[p] g O ∧ ∀ y : O, g y.val = padicValues A p D (e.symm y))

theorem basis_dimension : basisDimension A b p := by
  obtain ⟨D,hD,ec⟩ := A.trivialExtension.basisChart b
  obtain ⟨exp,he,he0,hadd,hparam,hreg⟩ :=
    VectorExtension.local_exp p ℚ_[p] A.trivialExtension D hD
  have hi := padicValues_injective A p D hD
  letI := ambientAbelian ℚ_[p] A
  letI : CompactSpace (A.pointsOver ℚ_[p]) := proper_fieldPoints_compact A.variety ℚ_[p]
  have hec : ∀ᶠ v in 𝓝 0, ContinuousAt exp v := by
    have ha := hadd
    change ∀ᶠ z in 𝓝 ((0 : Fin n → ℚ_[p]), (0 : Fin n → ℚ_[p])), _ at ha
    rw [nhds_prod_eq] at ha
    obtain ⟨X,hX,Y,hY,hXY⟩ := Filter.mem_prod_iff.mp ha
    have hU := inter_mem hX hY
    filter_upwards [hU] with x hx
    exact continuousAt_of_local_add exp he he0 hU
      (fun y hy z hz => hXY (show (y,z) ∈ X ×ˢ Y from ⟨hy.1,hz.2⟩)) x hx
  obtain ⟨log,V,d,hlog,hv,hinv,ho,hchart,he',ha,hb⟩ := log_of_local_exp
    (padicValues A p D) exp (padicValues_continuousAt_zero A p D)
    (padicValues_zero A p D hD) hi he he0 hec hadd (hreg D) hparam
  have heq : log.comp (A.extend ℚ_[p]) = A.basisLog b p ℚ_[p] :=
    A.normalizedLog_unique p D _ _
      (rational_parameter_limit p A D log V hv exp hinv (padicValues A p D)
        (fun x _ => padicValues_extend A p D x) hparam
        ((congrArg (padicValues A p D) he0).trans (padicValues_zero A p D hD)))
      (A.basisLog_normalized b p ℚ_[p] D hD ec)
  refine ⟨D,hD,exp,hparam,log,V,hlog,hv,hinv,ho,heq,?_⟩
  intro J hJ x Γ Z
  have hm : generatorMatrix p (A.extend ℚ_[p]) x log = basisLogMatrix A b p x := by
    ext i j
    exact congrFun (DFunLike.congr_fun heq (x j)) i
  have hr := generator_span_rank p (A.extend ℚ_[p]) x log hlog Γ rfl V hv
  rw [hm] at hr
  refine analytic_image p Z (V : Set (A.pointsOver ℚ_[p])) (fun _ hz => hz.2)
    log exp hlog he' hinv (padicValues A p D) d hchart ha hb _ ?_
  obtain ⟨B, hc, hB⟩ := closed_chart_subgroup (Γ.map (A.extend ℚ_[p])) V hv log hlog
  unfold Z
  rw [← hB] at hr ⊢
  exact ⟨Submodule.span ℚ_[p] (B : Set (Fin n → ℚ_[p])), hr, Submodule.subset_span,
    open_in_padic_span p B hc⟩

end
end Q484.Rank
