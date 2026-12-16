import Q484.Rank.TensorLog

namespace Q484.Rank

variable {G V D : Type*} [AddCommGroup G] [AddCommGroup V] [Module ℚ V]
  [DivisionRing D] [Module D (TensorProduct ℤ ℚ G)]

/-- Compatibility on integral representatives extends to the entire rationalization.
Only additivity on the target is needed, including for the base change inclusion. -/
theorem rationalLift_end_action (g : G →+ V) (T : D → V →+ V)
    (h : ∀ d : D, ∃ (n : ℕ) (f : G →+ G), 0 < n ∧ ∀ x : G,
      n • (d • rationalTensor G x) = rationalTensor G (f x) ∧
      n • T d (g x) = g (f x))
    (d : D) (v : TensorProduct ℤ ℚ G) :
    rationalLift g (d • v) = T d (rationalLift g v) := by
  obtain ⟨n, f, hn, hf⟩ := h d
  obtain ⟨a, ha, x, hx⟩ := rationalTensor_denominator v
  have hint : rationalLift g (d • rationalTensor G x) = T d (g x) := by
    have hz := congrArg (rationalLift g) (hf x).1
    rw [map_nsmul, rationalLift_apply, ← (hf x).2, ← sub_eq_zero, ← smul_sub] at hz
    rw [← Nat.cast_smul_eq_nsmul ℚ] at hz
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (by exact_mod_cast hn.ne'))
  let action : TensorProduct ℤ ℚ G →+ TensorProduct ℤ ℚ G :=
    { toFun := fun z => d • z
      map_zero' := smul_zero d
      map_add' := smul_add d }
  have hz : a • (rationalLift g (action v) - T d (rationalLift g v)) = 0 := by
    rw [smul_sub, ← map_zsmul, ← map_zsmul action, ← map_zsmul (T d),
      ← map_zsmul, hx, rationalLift_apply, sub_eq_zero]
    exact hint
  rw [← Int.cast_smul_eq_zsmul ℚ] at hz
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (by exact_mod_cast ha))

theorem rationalLift_linear_action (g : G →+ V) (T : D → V →ₗ[ℚ] V)
    (h : ∀ d : D, ∃ (n : ℕ) (f : G →+ G), 0 < n ∧ ∀ x : G,
      n • (d • rationalTensor G x) = rationalTensor G (f x) ∧
      n • T d (g x) = g (f x))
    (d : D) (v : TensorProduct ℤ ℚ G) :
    rationalLift g (d • v) = T d (rationalLift g v) :=
  rationalLift_end_action g (fun e => (T e).toAddMonoidHom) h d v

theorem rationalLift_smul_action [Module D V] (g : G →+ V)
    (h : ∀ d : D, ∃ (n : ℕ) (f : G →+ G), 0 < n ∧ ∀ x : G,
      n • (d • rationalTensor G x) = rationalTensor G (f x) ∧
      n • (d • g x) = g (f x))
    (d : D) (v : TensorProduct ℤ ℚ G) :
    rationalLift g (d • v) = d • rationalLift g v :=
  rationalLift_end_action g (fun e => {
    toFun := fun z => e • z
    map_zero' := smul_zero e
    map_add' := smul_add e }) h d v

end Q484.Rank
