import Q473Plus.Effect.Height
namespace Q473Plus.Effect
open Height
variable {K : Type*} [Field K] [AdmissibleAbsValues K]
    {I J N : Type*} [Finite I] [Finite J] [Finite N] {a : ℕ}

theorem canonical_forms (H : I → K) (T : J → K) (P : N → K)
    (hH : H ≠ 0) (hT : T ≠ 0)
    (f : I × J → MvPolynomial N K) (deg : ∀ i, (f i).IsHomogeneous a)
    (s : K) (hs : s ≠ 0)
    (eval : ∀ i j, (f (i,j)).eval P = s * (H i * T j ^ a)) :
    logHeight H + (a : ℝ) * logHeight T ≤
      (a : ℝ) * logHeight P + Real.log (max (mulHeightBound f) 1) := by
  have ht : T ^ a ≠ 0 := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hT
    exact fun h => pow_ne_zero a hj (congrFun h j)
  have e : (fun z => (f z).eval P) =
      s • (fun z : I × J => H z.1 * (T^a) z.2) := funext fun z => eval z.1 z.2
  have b := logHeight_eval_le deg P
  rw [e,logHeight_smul_eq_logHeight _ hs,logHeight_fun_mul_eq hH ht,logHeight_pow,add_comm
    (Real.log _)] at b
  exact b

theorem canonical_forms_lower (H : I → K) (T : J → K) (P : N → K)
    (hH : H ≠ 0) (hT : T ≠ 0) (ha : 0 < a)
    (f : I × J → MvPolynomial N K) (deg : ∀ i, (f i).IsHomogeneous a)
    (s : K) (hs : s ≠ 0)
    (eval : ∀ i j, (f (i,j)).eval P = s * (H i * T j ^ a)) :
    -Real.log (max (mulHeightBound f) 1) / a ≤ logHeight P - logHeight T := by
  refine canonical_lower_bound (T := logHeight T) (by exact_mod_cast ha) (logHeight_nonneg H) ?_
  rw [sub_add_cancel]
  exact canonical_forms H T P hH hT f deg s hs eval
end Q473Plus.Effect
