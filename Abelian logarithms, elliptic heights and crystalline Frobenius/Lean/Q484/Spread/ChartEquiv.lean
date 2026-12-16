import Q484.Spread.ChartTensor
import Q484.TangentBase.Good
import Q484.Spread.Fpqc

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.TangentBase Module
open scoped TensorProduct
namespace Q484.Spread
noncomputable section
variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {X : Over (Spec (.of F))} {Y : Over (Spec (.of K))}
  {e : fieldSource F ⟶ X} {d : fieldSource K ⟶ Y}
  (π : Y.left ⟶ X.left) (h₀ : d.left ≫ π = fieldSpecMap F K ≫ e.left)

theorem tangent_equiv (hp : IsPullback π Y.hom X.hom (fieldSpecMap F K))
    [FiniteDimensional F (lieSpace X e)] :
    ∃ T : (K ⊗[F] lieSpace X e) ≃ₗ[K] lieSpace Y d, ∀ v a,
      Lie.eval Y d (T (1 ⊗ₜ[F] v)) (localPull π h₀ a) = algebraMap F K (Lie.eval X e v a) := by
  obtain ⟨s, fs, C, b, hb, _⟩ :=
    completeParameters X e (ι := Empty) Empty.elim linearIndependent_empty_type
  have hx : Function.Bijective (fun v : lieSpace X e => fun i => Lie.eval X e v (C.germ i)) := by
    have he : (fun v : lieSpace X e => fun i => Lie.eval X e v (C.germ i)) =
        (fun v i => b i v) := by
      funext v i
      exact congrArg (fun f : Dual F (lieSpace X e) => f v) (hb i)
    rw [he]
    exact dual_coordinates_bijective b
  obtain ⟨P,hP⟩ := dual_basis_tensor_equiv K b
  let R : lieSpace Y d →ₗ[K] (s → K) :=
    LinearMap.pi fun i => germDifferential Y d (localPull π h₀ (C.germ i))
  let E := LinearEquiv.ofBijective R (eval_bijective_pull π h₀ hp C.germ hx)
  refine ⟨P.trans E.symm, fun v a => ?_⟩
  obtain ⟨w,hw⟩ := tangent_lift π h₀ hp v
  have he : (P.trans E.symm) (1 ⊗ₜ[F] v) = w := by
    apply E.injective
    rw [LinearEquiv.trans_apply, E.apply_symm_apply]
    funext i
    rw [hP, ← hb i]
    exact (hw (C.germ i)).symm
  rw [he]
  exact hw a

variable {ρ : Type} [Fintype ρ]

theorem chartGood_iff (hp : IsPullback π Y.hom X.hom (fieldSpecMap F K))
    [FiniteDimensional F (lieSpace X e)] (C : RegularChart X e ρ) :
    chartGood (pullChart C π h₀) ↔ chartGood C := by
  obtain ⟨T,hT⟩ := tangent_equiv π h₀ hp
  exact ⟨chartGood_descend_stalk C π h₀ T hT, chartGood_pull π h₀ hp C⟩

theorem Model.chartGood_iff (M : Model X Y)
    (h : d.left ≫ M.proj = fieldSpecMap F K ≫ e.left)
    [LocallyOfFiniteType X.hom] (C : RegularChart X e ρ) :
    chartGood (pullChart C M.proj h) ↔ chartGood C := by
  let := lieSpace_finite X e
  exact Q484.Spread.chartGood_iff M.proj h M.cartesian C

end
end Q484.Spread
