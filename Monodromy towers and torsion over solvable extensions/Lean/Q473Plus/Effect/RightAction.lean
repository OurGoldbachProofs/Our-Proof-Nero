import Q473Plus.Effect.OrderBound
namespace Q473Plus.Effect.Coleman
open Q473.Polar
variable {R : Type*} [NormedRing R] [NormedSpace ℚ R] [StarRing R] {P : ℕ}

def rightPair (a : R) : R × R →+ R × R where
  toFun x := (x.1*a,x.2*a)
  map_zero' := by simp
  map_add' x y := by simp [add_mul]

theorem skew_right (z a : R) (x : R × R) :
    skew z (rightPair a x) = rightPair a (skew z x) := by
  change (z*(x.2*a),-(star z*(x.1*a))) = ((z*x.2)*a,(-(star z*x.1))*a)
  simp only [mul_assoc, neg_mul]

theorem numerator_right (s : PolarPrime P) (z a : R) (x : Pairs R) :
    polarNum s.p s.a s.c (skew z) ((rightPair a).prodMap (rightPair a) x) =
      (rightPair a).prodMap (rightPair a) (polarNum s.p s.a s.c (skew z) x) := by
  change polarMix s.a s.c (polarCore s.p (skew z) (rightPair a x.1,rightPair a x.2)) =
    (rightPair a (polarMix s.a s.c (polarCore s.p (skew z) x)).1,
     rightPair a (polarMix s.a s.c (polarCore s.p (skew z) x)).2)
  simp only [polarMix_apply, polarCore_apply, skew_right, map_add, map_nsmul, map_zsmul]

theorem polar_right (s : PolarPrime P) (z : R) (x : Fin 4 → R) (a : R) :
    reblock (polarT s.prime.ne_zero s.a s.c (skew z)) (fun i => x i * a) =
      fun i => reblock (polarT s.prime.ne_zero s.a s.c (skew z)) x i * a := by
  let T := polarT s.prime.ne_zero s.a s.c (skew z)
  let f := (rightPair a).prodMap (rightPair a)
  have h (y : Pairs R) : T (f y) = f (T y) := by
    have hp : (s.p : ℚ) ≠ 0 := by exact_mod_cast s.prime.ne_zero
    apply smul_right_injective (Pairs R) hp
    change (s.p : ℚ) • T (f y) = (s.p : ℚ) • f (T y)
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul f]
    exact (polarT_clear s.prime.ne_zero s.a s.c (skew z) (f y)).trans
      ((numerator_right s z a y).trans (congrArg f (polarT_clear s.prime.ne_zero s.a s.c (skew z) y).symm))
  change pack (T (f (pack.symm x))) = _
  rw [h]
  funext i
  fin_cases i <;> rfl

end Q473Plus.Effect.Coleman

