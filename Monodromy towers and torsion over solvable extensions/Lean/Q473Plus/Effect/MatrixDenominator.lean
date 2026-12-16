import Q473Plus.Effect.PullbackIntegral
import Q473Plus.Effect.PolarDet

namespace Q473Plus.Effect.Coleman
open Q473.Polar Matrix
open scoped Matrix
variable {R : Type*} [NormedRing R] [NormedSpace ℚ R] [StarRing R] {P : ℕ}

theorem matrix_denom (L : Subring R) (hs : ∀ z ∈ L, star z ∈ L)
    (s : PolarPrime P) (z : L) (i j : Fin 4) :
    s.p • actionMatrix (shearAction z.val s) i j ∈ L ∧
    s.p • actionMatrix (shearAction z.val s).symm i j ∈ L := by
  let v : Fin 4 → R := Pi.single j (1:R)
  have hv : v ∈ fourIntegral L.toAddSubgroup := by
    intro a
    change v a ∈ L
    by_cases ha : a = j <;> simp [v, Pi.single_apply, ha]
  obtain ⟨f,g⟩ := reblock_den L.toAddSubgroup s (skew z.val) (skew_stable L hs z) v hv
  exact ⟨f i,g i⟩

theorem inverse_action (s : PolarPrime P) (z : R) :
    actionMatrix (shearAction z s) * actionMatrix (shearAction z s).symm = 1 ∧
    actionMatrix (shearAction z s).symm * actionMatrix (shearAction z s) = 1 := by
  let T := shearAction z s
  have comm (x : Fin 4 → R) (a : R) : T.symm (fun i => x i*a) = fun i => T.symm x i*a := by
    apply T.injective
    rw [T.apply_symm_apply]
    exact ((polar_right s z (T.symm x) a).trans
      (congrArg (fun y : Fin 4 → R => fun i => y i*a) (T.apply_symm_apply x))).symm
  have forward := actionMatrix_apply T (polar_right s z)
  have backward := actionMatrix_apply T.symm comm
  change actionMatrix T * actionMatrix T.symm = 1 ∧ actionMatrix T.symm * actionMatrix T = 1
  constructor
  · apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec, backward, forward, T.apply_symm_apply, Matrix.one_mulVec]
  · apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec, forward, backward, T.symm_apply_apply, Matrix.one_mulVec]

end Q473Plus.Effect.Coleman
