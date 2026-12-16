import Q484.Spread.ChartEquiv
import Q484.TangentBase.Basis

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Spread
open scoped TensorProduct
namespace Q484.TangentBase
noncomputable section

variable {K : Type} [Field K] {A : Over (Spec (.of K))}
    (L : Type) [Field L] [Algebra K L] (e : fieldSource K ⟶ A)

theorem baseTangentEquiv_exists [FiniteDimensional K (lieSpace A e)] :
    ∃ T : (L ⊗[K] lieSpace A e) ≃ₗ[L] lieSpace (ambientBase A L) (baseOrigin L e),
      ∀ v a, Lie.eval _ _ (T (1 ⊗ₜ[K] v)) (baseLocal L e a) =
        algebraMap K L (Lie.eval A e v a) :=
  tangent_equiv (baseProj A L) (baseOrigin_proj L e)
    (IsPullback.of_hasPullback A.hom (fieldSpecMap K L))

theorem baseTangentEquiv_unique
    (T U : (L ⊗[K] lieSpace A e) ≃ₗ[L] lieSpace (ambientBase A L) (baseOrigin L e))
    (hT : ∀ v a, Lie.eval _ _ (T (1 ⊗ₜ[K] v)) (baseLocal L e a) =
        algebraMap K L (Lie.eval A e v a))
    (hU : ∀ v a, Lie.eval _ _ (U (1 ⊗ₜ[K] v)) (baseLocal L e a) =
        algebraMap K L (Lie.eval A e v a)) : T = U := by
  have he (v : lieSpace A e) : T (1 ⊗ₜ[K] v) = U (1 ⊗ₜ[K] v) :=
    tangent_restrict_injective (baseProj A L) (baseOrigin_proj L e)
      (IsPullback.of_hasPullback A.hom (fieldSpecMap K L))
      (fun a => (hT v a).trans (hU v a).symm)
  apply LinearEquiv.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul c v =>
    have hc : c ⊗ₜ[K] v = c • ((1 : L) ⊗ₜ[K] v) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hc, map_smul, map_smul, he]

variable {e} {ρ : Type} [Fintype ρ] (C : RegularChart A e ρ)

theorem baseChart_tensor (h : chartGood C) :
    ∃ T : (L ⊗[K] lieSpace A e) ≃ₗ[L] lieSpace (ambientBase A L) (baseOrigin L e),
      (∀ v a, Lie.eval _ _ (T (1 ⊗ₜ[K] v)) (baseLocal L e a) =
        algebraMap K L (Lie.eval A e v a)) ∧
      ∀ v i, baseCoordinates L C h (T (1 ⊗ₜ[K] v)) i =
        algebraMap K L (chartDerivative C v i) := by
  let E := LinearEquiv.ofBijective (chartDerivative C) h.2
  letI : FiniteDimensional K (lieSpace A e) := Module.Finite.of_injective E.toLinearMap E.injective
  obtain ⟨T, hT⟩ := baseTangentEquiv_exists L e
  refine ⟨T, hT, fun v i => ?_⟩
  change Lie.eval _ _ (T (1 ⊗ₜ[K] v)) ((baseChart L C).germ i) = _
  rw [← baseChart_germ]
  exact hT v (C.germ i)

end
end Q484.TangentBase
