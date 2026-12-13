import Geometry

namespace E949
variable {ι : Type} {U : Set (ι → ℚ)} {p x : ι → ℚ} {a : ℚ}

/-- A finite list of labelled leaves, with integer multiplicities.
The two homogeneous equations recover both the barycentre and the marked mass. -/
theorem Mix.integerWeights (h : Mix p U x a) :
    ∃ (n : ℕ) (J : Type) (_ : Fintype J) (w : J → ℕ)
      (y : J → ι → ℚ) (b : J → ℚ),
      (∀ j, (y j = p ∧ b j = 1) ∨ (y j ∈ U ∧ b j = 0)) ∧
      (∑ j, w j) = 2 ^ n ∧
      (∀ i, ∑ j, (w j : ℚ) * y j i = 2 ^ n * x i) ∧
      (∑ j, (w j : ℚ) * b j) = 2 ^ n * a := by
  induction h with
  | point =>
    refine ⟨0, Unit, inferInstance, fun _ => 1, fun _ => p, fun _ => 1, ?_⟩
    simp
  | @offset x hx =>
    refine ⟨0, Unit, inferInstance, fun _ => 1, fun _ => x, fun _ => 0, ?_⟩
    simp [hx]
  | @pair x y a b _ _ ih ik =>
    obtain ⟨n,J,instJ,w,u,c,hu,hw,hx,ha⟩ := ih
    obtain ⟨m,K,instK,v,t,d,ht,hv,hy,hb⟩ := ik
    letI : Fintype J := instJ
    letI : Fintype K := instK
    refine ⟨n+m+1, J ⊕ K, inferInstance,
      Sum.elim (fun j => 2^m * w j) (fun k => 2^n * v k),
      Sum.elim u t, Sum.elim c d, ?_, ?_, ?_, ?_⟩
    · rintro (j|k)
      · exact hu j
      · exact ht k
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        ← Finset.mul_sum, hw, hv, pow_succ, pow_add]
      ring
    · intro i
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← Finset.mul_sum, hx, hy, mid,
        pow_succ, pow_add]
      ring
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← Finset.mul_sum, ha, hb,
        pow_succ, pow_add]
      ring

theorem Mix.weights (h : Mix p U x a) :
    ∃ (n : ℕ) (J : Type) (_ : Fintype J) (w : J → ℕ) (y : J → ι → ℚ),
      (∑ j, w j) = 2 ^ n ∧ (∀ j, y j ∈ insert p U) ∧
      x = fun i => ∑ j, ((w j : ℚ) / 2 ^ n) * y j i := by
  obtain ⟨n,J,inst,w,y,b,hy,hw,hx,_⟩ := h.integerWeights
  refine ⟨n,J,inst,w,y,hw,?_,?_⟩
  · intro j
    exact Set.mem_insert_iff.mpr ((hy j).imp And.left And.left)
  · funext i
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, hx i, mul_div_cancel_left₀ _ (by positivity)]

#print axioms Mix.weights
end E949
