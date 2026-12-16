import Q484.Curve.SigmaPeriodIntegral

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank Module
open scoped TensorProduct Matrix CategoryTheory.MonObj
attribute [local instance] endRatAlgebra
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

private theorem sigmaPeriodStableModule {E V : Type*} [Ring E] [Algebra ℚ E]
    [AddCommGroup V] [Module ℚ V] (M : Submodule ℚ V) (r : E →+* Module.End ℚ V)
    (h : ∀ z : E, ∀ x : M, r z x.val ∈ M) :
    ∃ I : Module E M, letI := I;
      IsScalarTower ℚ E M ∧ ∀ (u : E) (x : M), M.subtype (u • x) = r u x.val := by
  let I : Module E M := {
    smul u x := ⟨r u x.val,h u x⟩
    one_smul := by intro x; apply Subtype.ext; change r 1 x.val = x.val; rw [map_one]; rfl
    mul_smul := by
      intro u v x
      apply Subtype.ext
      change r (u*v) x.val = r u (r v x.val)
      rw [map_mul]; rfl
    smul_add := by
      intro u x y
      exact Subtype.ext (map_add (r u) x.val y.val)
    smul_zero := by intro u; exact Subtype.ext (map_zero (r u))
    add_smul := by
      intro u v x
      apply Subtype.ext
      change r (u+v) x.val = r u x.val + r v x.val
      rw [map_add]; rfl
    zero_smul := by intro x; apply Subtype.ext; change r 0 x.val = 0; rw [map_zero]; rfl }
  refine ⟨I,?_,fun _ _ => rfl⟩
  constructor
  intro q u x
  apply Subtype.ext
  change r (q • u) x.val = q • r u x.val
  exact DFunLike.congr_fun (map_smul r.toAddMonoidHom.toRatLinearMap q u) x.val

theorem sigmaPeriodModule {F : Type} [Field F] [CharZero F] [Algebra F ℂ]
    {d : ℕ} (A : AbelianVariety F)
    (basis : Basis (Fin d) F (lieSpace A.variety A.origin))
    (ρ : (ℚ ⊗[ℤ] fieldEndRing A F) →ₐ[ℚ] Module.End F (Fin d → F))
    (deriv : ∀ f : A.variety ⟶ A.variety, ∀ [IsMonHom f],
      ρ (rationalTensor _ (fieldEnd A F f)) =
        Matrix.toLin' (LinearMap.toMatrix basis basis (factorDifferential A A f)))
    (b : Fin (2*d) → Fin d → ℂ)
    (stable : ∀ (f : A.variety ⟶ A.variety) [IsMonHom f] i,
      (LinearMap.toMatrix basis basis (factorDifferential A A f)).map
        (algebraMap F ℂ) *ᵥ b i ∈ AddSubgroup.closure (Set.range b)) :
    let M := Submodule.span ℚ (Set.range b)
    ∃ I : Module (ℚ ⊗[ℤ] fieldEndRing A F) M, letI := I;
      IsScalarTower ℚ (ℚ ⊗[ℤ] fieldEndRing A F) M ∧
      ∀ (f : A.variety ⟶ A.variety) [IsMonHom f] (x : M),
        M.subtype (rationalTensor _ (fieldEnd A F f) • x) =
          (LinearMap.toMatrix basis basis (factorDifferential A A f)).map
            (algebraMap F ℂ) *ᵥ M.subtype x := by
  let M := Submodule.span ℚ (Set.range b)
  let r : (ℚ ⊗[ℤ] fieldEndRing A F) →+* Module.End ℚ (Fin d → ℂ) := {
    toFun u := (Matrix.toLin' ((algebraMap F ℂ).mapMatrix
      (LinearMap.toMatrix' (ρ u)))).restrictScalars ℚ
    map_zero' := by rw [map_zero,map_zero,map_zero,map_zero]; rfl
    map_one' := by
      rw [map_one]
      change (Matrix.toLin' ((algebraMap F ℂ).mapMatrix
        (LinearMap.toMatrix' (LinearMap.id : Module.End F (Fin d → F))))).restrictScalars ℚ = _
      rw [LinearMap.toMatrix'_id,map_one,Matrix.toLin'_one]; rfl
    map_add' := by intros; rw [map_add,map_add,map_add,map_add]; rfl
    map_mul' := by
      intro u v
      rw [map_mul,show ρ u * ρ v = (ρ u).comp (ρ v) from rfl,
        LinearMap.toMatrix'_comp,map_mul,Matrix.toLin'_mul]
      rfl }
  have eval (f : A.variety ⟶ A.variety) [IsMonHom f] (x : Fin d → ℂ) :
      r (rationalTensor _ (fieldEnd A F f)) x =
        (LinearMap.toMatrix basis basis (factorDifferential A A f)).map
          (algebraMap F ℂ) *ᵥ x := by
    change (LinearMap.toMatrix' (ρ (rationalTensor _ (fieldEnd A F f)))).map
      (algebraMap F ℂ) *ᵥ x = _
    rw [deriv,LinearMap.toMatrix'_toLin']
  have le : AddSubgroup.closure (Set.range b) ≤ M.toAddSubgroup := by
    rw [AddSubgroup.closure_le]
    intro y hy
    exact Submodule.subset_span hy
  have int (z : fieldEndRing A F) : M ≤ M.comap (r (rationalTensor _ z)) := by
    obtain ⟨f,hf,rfl⟩ := fieldEnd_surjective A F z
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change r (rationalTensor _ (fieldEnd A F f)) (b i) ∈ M
    rw [eval]
    exact le (stable f i)
  have rat (u : ℚ ⊗[ℤ] fieldEndRing A F) (x : M) : r u x.val ∈ M := by
    obtain ⟨n,hn,z,hz⟩ := rationalTensor_denominator u
    have h : r (rationalTensor _ z) x.val ∈ M := int z x.property
    rw [← hz,map_zsmul,LinearMap.smul_apply,← Int.cast_smul_eq_zsmul ℚ] at h
    simpa only [inv_smul_smul₀ (Int.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0)] using
      M.smul_mem (n : ℚ)⁻¹ h
  obtain ⟨I,tower,action⟩ := sigmaPeriodStableModule M r rat
  refine ⟨I,tower,?_⟩
  intro f hf x
  exact (action _ x).trans (eval f x.val)

end Q484.Curve
