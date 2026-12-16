import Q484.Spread.Chart
import Q484.Geometry.TotalFinite

open CategoryTheory AlgebraicGeometry Q484.Geometry Module
open scoped TensorProduct CategoryTheory.MonObj

namespace Q484.Spread
noncomputable section

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {ρ : Type} [Fintype ρ]

private theorem tensor_one_injective (K : Type) [Field K] [Algebra F K]
    {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    Function.Injective (fun v : V => (1 : K) ⊗ₜ[F] v) := by
  intro v w h
  apply (Module.bijective_dual_eval F V).1
  ext f
  change f v = f w
  apply (algebraMap F K).injective
  have hh := congrArg (fun z : K ⊗[F] V => TensorProduct.rid F K (LinearMap.baseChange K f z)) h
  simpa only [LinearMap.baseChange_tmul, TensorProduct.rid_tmul, Algebra.smul_def,
    mul_one] using hh

section
variable {X : Over (Spec (.of F))} {Y : Over (Spec (.of K))}
  {e : fieldSource F ⟶ X} {d : fieldSource K ⟶ Y}
  (C : RegularChart X e ρ) (π : Y.left ⟶ X.left)
  (h₀ : d.left ≫ π = fieldSpecMap F K ≫ e.left)

def chartDerivative : lieSpace X e →ₗ[F] (ρ → F) where
  toFun v i := Lie.eval X e v (C.germ i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def chartGood : Prop :=
  (∀ i, C.evalK e C.he i = 0) ∧ Function.Bijective (chartDerivative C)

variable (T : (K ⊗[F] lieSpace X e) ≃ₗ[K] lieSpace Y d)
  (hT : ∀ v i, Lie.eval Y d (T (1 ⊗ₜ[F] v)) ((pullChart C π h₀).germ i) =
    algebraMap F K (Lie.eval X e v (C.germ i)))

include hT in
theorem chartDerivative_injective_descend [FiniteDimensional F (lieSpace X e)]
    (hi : Function.Injective (chartDerivative (pullChart C π h₀))) :
    Function.Injective (chartDerivative C) := by
  intro v w h
  apply tensor_one_injective (F := F) K
  apply T.injective
  apply hi
  funext i
  exact (hT v i).trans ((congrArg (algebraMap F K) (congrFun h i)).trans (hT w i).symm)

include hT in
theorem chartGood_descend [FiniteDimensional F (lieSpace X e)]
    (hg : chartGood (pullChart C π h₀)) : chartGood C := by
  constructor
  · intro i
    apply (algebraMap F K).injective
    rw [map_zero, ← evalK_pull C π h₀ e d h₀ C.he (pullChart C π h₀).he i]
    exact hg.1 i
  · have hi := chartDerivative_injective_descend C π h₀ T hT hg.2.1
    have hd : finrank F (lieSpace X e) = finrank F (ρ → F) := by
      calc
        _ = finrank K (K ⊗[F] lieSpace X e) := Module.finrank_baseChange.symm
        _ = finrank K (lieSpace Y d) := T.finrank_eq
        _ = finrank K (ρ → K) :=
          (LinearEquiv.ofBijective (chartDerivative (pullChart C π h₀)) hg.2).finrank_eq
        _ = _ := by simp only [Module.finrank_pi_fintype, Module.finrank_self]
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := chartDerivative C) hd).mp hi⟩
end

variable {A : AbelianVariety F} {B : AbelianVariety K}

theorem goodParameters_descend (C : A.parameters ρ)
    (π : B.variety.left ⟶ A.variety.left)
    (h₀ : B.origin.left ≫ π = fieldSpecMap F K ≫ A.origin.left)
    (T : (K ⊗[F] lieSpace A.variety A.origin) ≃ₗ[K] lieSpace B.variety B.origin)
    (hT : ∀ v i, Lie.eval B.variety B.origin (T (1 ⊗ₜ[F] v)) ((pullChart C π h₀).germ i) =
      algebraMap F K (Lie.eval A.variety A.origin v (C.germ i)))
    (hg : B.goodParameters (pullChart C π h₀)) : A.goodParameters C := by
  let := lieSpace_finite A.variety A.origin
  exact chartGood_descend C π h₀ T hT hg

theorem vectorGoodParameters_descend {E : VectorExtension A} {D : VectorExtension B}
    (C : E.parameters ρ) (π : D.total.left ⟶ E.total.left)
    (h₀ : D.origin.left ≫ π = fieldSpecMap F K ≫ E.origin.left)
    (T : (K ⊗[F] lieSpace E.total E.origin) ≃ₗ[K] lieSpace D.total D.origin)
    (hT : ∀ v i, Lie.eval D.total D.origin (T (1 ⊗ₜ[F] v)) ((pullChart C π h₀).germ i) =
      algebraMap F K (Lie.eval E.total E.origin v (C.germ i)))
    (hg : D.goodParameters (pullChart C π h₀)) : E.goodParameters C := by
  let := E.tangent_finite
  exact chartGood_descend C π h₀ T hT hg

end
end Q484.Spread
