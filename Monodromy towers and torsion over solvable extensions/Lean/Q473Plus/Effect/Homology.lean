import Q473Plus.Effect.MatrixMatch
import Q473Plus.Effect.PolarDet
namespace Q473Plus.Effect.Coleman
open Q473.Polar Module
variable {R V : Type*} [NormedRing R] [NormedSpace ℚ R] [StarRing R]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] {P : ℕ}

def skewModule (z : R) : V × V →+ V × V where
  toFun x := (z • x.2, -(star z • x.1))
  map_zero' := by simp
  map_add' x y := by simp [smul_add, add_comm]

def evalPair (x : V) : R × R →+ V × V where
  toFun y := (y.1 • x,y.2 • x)
  map_zero' := by simp
  map_add' y z := by simp [add_smul]

theorem skew_eval (z : R) (x : V) (y : R × R) :
    skewModule z (evalPair x y) = evalPair x (skew z y) := by
  change (z • y.2 • x, -(star z • y.1 • x)) = ((z*y.2) • x, (-(star z*y.1)) • x)
  simp only [mul_smul, neg_smul]

theorem eval_num (s : PolarPrime P) (z : R) (x : V) (y : Pairs R) :
    polarNum s.p s.a s.c (skewModule z) ((evalPair x).prodMap (evalPair (R := R) x) y) =
      (evalPair x).prodMap (evalPair (R := R) x) (polarNum s.p s.a s.c (skew z) y) := by
  change polarMix s.a s.c (polarCore s.p (skewModule z) (evalPair x y.1,evalPair x y.2)) =
    (evalPair x (polarMix s.a s.c (polarCore s.p (skew z) y)).1,
     evalPair x (polarMix s.a s.c (polarCore s.p (skew z) y)).2)
  simp only [polarMix_apply, polarCore_apply, skew_eval, map_add, map_nsmul, map_zsmul]

noncomputable def homologyAction (z : R) (s : PolarPrime P) :
    (Fin 4 → V) ≃ₗ[ℚ] (Fin 4 → V) :=
  reblock (polarT s.prime.ne_zero s.a s.c (skewModule z))

set_option maxHeartbeats 600000 in
theorem eval_action (s : PolarPrime P) (z : R) (x : V) (y : Fin 4 → R) :
    homologyAction z s (fun i => y i • x) = fun i => shearAction z s y i • x := by
  let T := polarT s.prime.ne_zero s.a s.c (skewModule (V := V) z)
  let U := polarT s.prime.ne_zero s.a s.c (skew z)
  let f := (evalPair (R := R) x).prodMap (evalPair (R := R) x)
  have h (w : Pairs R) : T (f w) = f (U w) := by
    have hp : (s.p : ℚ) ≠ 0 := by exact_mod_cast s.prime.ne_zero
    apply smul_right_injective (Pairs V) hp
    change (s.p : ℚ) • T (f w) = (s.p : ℚ) • f (U w)
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul f]
    unfold T U
    rw [polarT_clear, polarT_clear]
    exact eval_num s z x w
  change pack (T (f (pack.symm y))) = _
  rw [h]
  funext i
  fin_cases i <;> rfl

theorem det_homology [FiniteDimensional ℚ V] (s : PolarPrime P) (z : R) :
    (homologyAction (V := V) z s).toLinearMap.det = 1 := by
  let T := polarT s.prime.ne_zero s.a s.c (skewModule (V := V) z)
  exact (LinearMap.det_conj T.toLinearMap pack).trans
    (det_polar s.p s.prime.ne_zero s.a s.c (skewModule (V := V) z))

end Q473Plus.Effect.Coleman


