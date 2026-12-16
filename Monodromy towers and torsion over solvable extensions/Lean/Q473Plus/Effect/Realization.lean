import Q473Plus.Effect.Homology
import Q473Plus.Effect.MatrixDenominator
namespace Q473Plus.Effect.Coleman
open Q473.Polar Module
variable {R V : Type*} [NormedRing R] [NormedSpace ℚ R] [StarRing R]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] {P : ℕ}

theorem realization (s : PolarPrime P) (z : R) (x : Fin 4 → V) (i : Fin 4) :
    homologyAction z s x i = ∑ j, actionMatrix (shearAction z s) i j • x j := by
  let b : Fin 4 → Fin 4 → R := fun j => Pi.single j 1
  have split : (∑ j : Fin 4, (fun k => b j k • x j)) = x := by
    funext k
    simp [Finset.sum_apply, b, Pi.single_apply]
  conv_lhs => rw [← split, map_sum]
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact congrFun (eval_action s z (x j) (b j)) i

theorem realization_det [FiniteDimensional ℚ V] (s : PolarPrime P) (z : R)
    (T : Module.End ℚ (Fin 4 → V))
    (act : ∀ x i, T x i = ∑ j, actionMatrix (shearAction z s) i j • x j) :
    T.det = 1 := by
  have eq : T = (homologyAction (V := V) z s).toLinearMap := by
    apply LinearMap.ext
    intro x
    funext i
    exact (act x i).trans (realization s z x i).symm
  rw [eq, det_homology]

end Q473Plus.Effect.Coleman
