import Q473Plus.ActualSpecializations
import Q473Plus.Cad.StratumImages
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
variable {p g d : ℕ} [Fact p.Prime]
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]

theorem integralTypes_of_strata (analytic : GeometricUniformisation)
    (dual : ∀ i : Member g d, Gal i.K →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    {X : Type*} (C : Set (Set X)) (top : Set.univ ∈ C)
    (wf : WellFounded (fun A B : ↥C => A.val ⊂ B.val))
    (k : X → Type) [∀ x, Field (k x)] [∀ x, NumberField (k x)]
    (τ : ∀ x, (AlgebraicClosure (k x) ≃ₐ[k x] AlgebraicClosure (k x)) →* Ambient)
    (cont : ∀ x, Continuous (τ x))
    (step : ∀ Y ∈ C, Y.Nonempty →
      ∃ Z ∈ C, Z ⊂ Y ∧ ∃ R : Set (Subgroup Ambient), R.Finite ∧
        ∀ x ∈ Y \ Z, ∃ H ∈ R, ∃ a : Ambient, (τ x).range = H.map (MulAut.conj a).toMonoidHom)
    (fibres : ∀ i, ∃ (x : X) (E : IntermediateField (k x) (AlgebraicClosure (k x)))
      (_ : FiniteDimensional (k x) E), Module.finrank (k x) E ≤ d ∧
      ∃ b : Ambient, ((MulAut.conj b).toMonoidHom.comp (zarhinRep analytic i (dual i))).range =
        E.fixingSubgroup.map (τ x)) : IntegralTypes g d p := by
  obtain ⟨S,fin,cover⟩ := Cad.stratum_images C wf (fun x => (τ x).range) step Set.univ top
  apply integralTypes_of_specializations analytic dual S fin
  intro i
  obtain ⟨x,E,fd,deg,b,hb⟩ := fibres i
  obtain ⟨H,hH,a,ha⟩ := cover x (Set.mem_univ x)
  let f := (MulAut.conj a⁻¹).toMonoidHom.comp (τ x)
  have eq : f.range = H := by
    change ((MulAut.conj a⁻¹).toMonoidHom.comp (τ x)).range = H
    rw [MonoidHom.range_comp,ha,Subgroup.map_map]
    have inv : (MulAut.conj a⁻¹).toMonoidHom.comp (MulAut.conj a).toMonoidHom =
        MonoidHom.id Ambient := by ext y; simp [MulAut.conj_apply,mul_assoc]
    rw [inv,Subgroup.map_id]
  subst H
  have cf : Continuous f := by
    change Continuous (fun y => a⁻¹ * τ x y * (a⁻¹)⁻¹)
    exact (continuous_const.mul (cont x)).mul continuous_const
  refine ⟨_,hH,k x,inferInstance,inferInstance,E,fd,deg,f.rangeRestrict,f.rangeRestrict_surjective,cf.subtype_mk _,a⁻¹*b,?_⟩
  have prod : (MulAut.conj (a⁻¹*b)).toMonoidHom.comp (zarhinRep analytic i (dual i)) =
      (MulAut.conj a⁻¹).toMonoidHom.comp ((MulAut.conj b).toMonoidHom.comp
        (zarhinRep analytic i (dual i))) := by
    ext y
    simp [MulAut.conj_apply,mul_assoc]
  rw [prod,MonoidHom.range_comp,hb,Subgroup.map_map]
  rfl
end Q473Plus
