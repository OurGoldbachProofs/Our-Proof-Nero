import Q484.Curve.SigmaPeriodIntegral
import Q484.Curve.GeometricEndDifferential
import Q484.Curve.EndTorsionFree

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank Module
open scoped TensorProduct Matrix CategoryTheory.MonObj
attribute [local instance] endRatAlgebra
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

theorem sigmaPeriodFiniteEnd {F : Type} [Field F] [CharZero F] [IsAlgClosed F] [Algebra F ℂ]
    {d : ℕ} (A : AbelianVariety F)
    (basis : Basis (Fin d) F (lieSpace A.variety A.origin))
    (ρ : (ℚ ⊗[ℤ] fieldEndRing A F) →ₐ[ℚ] Module.End F (Fin d → F))
    (deriv : ∀ f : A.variety ⟶ A.variety, ∀ [IsMonHom f],
      ρ (rationalTensor _ (fieldEnd A F f)) =
        Matrix.toLin' (LinearMap.toMatrix basis basis (factorDifferential A A f)))
    (inj : Function.Injective ρ)
    (b : Basis (Fin (2*d)) ℝ (Fin d → ℂ))
    (stable : ∀ (f : A.variety ⟶ A.variety) [IsMonHom f] i,
      (LinearMap.toMatrix basis basis (factorDifferential A A f)).map
        (algebraMap F ℂ) *ᵥ b i ∈ AddSubgroup.closure (Set.range b))
    (ff : A.MilneFiniteFlat) : Module.Finite ℤ ↥(fieldEndRing A F) := by
  let M := Submodule.span ℤ (Set.range b)
  let m := fun z : fieldEndRing A F =>
    (algebraMap F ℂ).mapMatrix (LinearMap.toMatrix' (ρ (rationalTensor _ z)))
  have mem (z : fieldEndRing A F) (i : Fin (2*d)) : m z *ᵥ b i ∈ M := by
    obtain ⟨f,hf,rfl⟩ := fieldEnd_surjective A F z
    change (LinearMap.toMatrix' (ρ (rationalTensor _ (fieldEnd A F f)))).map
      (algebraMap F ℂ) *ᵥ b i ∈ M.toAddSubgroup
    unfold M
    rw [deriv,LinearMap.toMatrix'_toLin',Submodule.span_int_eq_addSubgroupClosure]
    exact stable f i
  let r : fieldEndRing A F →+ (Fin (2*d) → M) := {
    toFun z i := ⟨m z *ᵥ b i,mem z i⟩
    map_zero' := by
      funext i
      apply Subtype.ext
      change m 0 *ᵥ b i = 0
      unfold m
      rw [map_zero,map_zero,map_zero,map_zero,Matrix.zero_mulVec]
    map_add' := by
      intro u v
      funext i
      apply Subtype.ext
      change m (u+v) *ᵥ b i = m u *ᵥ b i + m v *ᵥ b i
      unfold m
      rw [map_add,map_add,map_add,map_add,Matrix.add_mulVec] }
  letI : Module.Finite ℤ ↥M := by unfold M; infer_instance
  apply Module.Finite.of_injective r.toIntLinearMap
  intro u v h
  have he : (Matrix.toLin' (m u)).restrictScalars ℝ =
      (Matrix.toLin' (m v)).restrictScalars ℝ := by
    apply b.ext
    intro i
    exact congrArg (fun a : Fin (2*d) → M => (a i).val) h
  have eq : Matrix.toLin' (m u) = Matrix.toLin' (m v) :=
    LinearMap.ext fun x => DFunLike.congr_fun he x
  apply endTensorInjective (fieldEndRing A F) (geometricEndDivisible A ff)
  apply inj
  apply LinearMap.toMatrix'.injective
  ext i j
  apply (algebraMap F ℂ).injective
  exact congrArg (fun B => B i j) (Matrix.toLin'.injective eq)

end Q484.Curve
