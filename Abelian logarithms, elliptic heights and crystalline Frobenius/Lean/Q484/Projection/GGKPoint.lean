import Q484.Projection.GGKFractions
import Q484.Geometry.Abelian
import Q484.Geometry.AffineEval
import Q484.Main.EvalNonzero

open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.AddChange

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem ggk_point {K : Type} [Field K] {A : AbelianVariety K}
    {U V : A.variety.left.Opens} (hU : IsAffineOpen U) (r : Γ(A.variety.left, U))
    (hr : A.variety.left.basicOpen r ≤ V) {J : Type} [Fintype J]
    (s : J → Γ(A.variety.left, V)) :
    ∃ z : Option J → Γ(A.variety.left, U),
      ∀ (F : Type) [Field F] [Algebra K F] (y : A.pointsOver F)
        (hu : y.toMul.left (⊥ : PrimeSpectrum F) ∈ U)
        (hv : y.toMul.left (⊥ : PrimeSpectrum F) ∈ V)
        (_hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ A.variety.left.basicOpen r),
        ambientEval U y.toMul hu (z none) ≠ 0 ∧
          ∀ j, ambientEval V y.toMul hv (s j) =
            ambientEval U y.toMul hu (z (some j)) / ambientEval U y.toMul hu (z none) := by
  obtain ⟨n, b, hb⟩ := Q484.Projection.ggk_fractions hU r hr s
  refine ⟨fun j => j.elim (r ^ n) b, ?_⟩
  intro F _ _ y hu hv hy
  have hn : ambientEval U y.toMul hu (r ^ n) ≠ 0 := by
    rw [map_pow, ambientEval_apply]
    exact pow_ne_zero n ((Q484.Main.eval_nonzero y.toMul.left r hu).mpr hy)
  refine ⟨hn, fun j => (eq_div_iff hn).mpr ?_⟩
  have he := congrArg (fun t => ambientEval (A.variety.left.basicOpen r) y.toMul hy t) (hb j)
  rw [map_mul, ambientEval_apply, ambientEval_apply, ambientEval_apply,
    Q484.Main.eval_restrict, Q484.Main.eval_restrict, Q484.Main.eval_restrict] at he
  rw [mul_comm]
  exact he.symm

end Q484.AddChange
