import Mathlib

namespace Q484.Crystal

open MvPolynomial

noncomputable section

variable (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
  {ι κ : Type*}

-- The constant functions of the marked tuple expressible as quotients of
-- joint polynomials form a field. Both evaluations are constant separately.
private def jointConstants (ι : Type*) (a : κ → K) : IntermediateField F K where
  carrier := {x | ∃ (p q : MvPolynomial (ι ⊕ κ) F) (d : K), d ≠ 0 ∧
    ∀ n : ι → K, aeval (Sum.elim n a) p = x * d ∧ aeval (Sum.elim n a) q = d}
  zero_mem' := ⟨0, 1, 1, one_ne_zero, by simp⟩
  one_mem' := ⟨1, 1, 1, one_ne_zero, by simp⟩
  algebraMap_mem' r := ⟨C r, 1, 1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro x y ⟨p, q, d, hd, h⟩ ⟨r, s, e, he, k⟩
    refine ⟨p * s + r * q, q * s, d * e, mul_ne_zero hd he, fun n => ?_⟩
    refine ⟨?_, by rw [map_mul, (h n).2, (k n).2]⟩
    simp only [map_add, map_mul, (h n).1, (h n).2, (k n).1, (k n).2]
    ring
  mul_mem' := by
    rintro x y ⟨p, q, d, hd, h⟩ ⟨r, s, e, he, k⟩
    refine ⟨p * r, q * s, d * e, mul_ne_zero hd he, fun n => ?_⟩
    refine ⟨?_, by rw [map_mul, (h n).2, (k n).2]⟩
    simp only [map_mul, (h n).1, (k n).1]
    ring
  inv_mem' := by
    rintro x ⟨p, q, d, hd, h⟩
    by_cases hx : x = 0
    · subst x
      exact ⟨0, 1, 1, one_ne_zero, by simp⟩
    refine ⟨q, p, x * d, mul_ne_zero hx hd, fun n => ?_⟩
    exact ⟨by rw [(h n).2, inv_mul_cancel_left₀ hx], (h n).1⟩

private theorem clearJoint (a : κ → K)
    (p : MvPolynomial ι (IntermediateField.adjoin F (Set.range a))) :
    ∃ (r s : MvPolynomial (ι ⊕ κ) F) (d : K), d ≠ 0 ∧
      ∀ n : ι → K, aeval (Sum.elim n a) r = aeval n p * d ∧
        aeval (Sum.elim n a) s = d := by
  have le : IntermediateField.adjoin F (Set.range a) ≤ jointConstants F ι a := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨X (Sum.inr i), 1, 1, one_ne_zero, by simp⟩
  induction p using MvPolynomial.induction_on with
  | C x =>
    obtain ⟨r, s, d, hd, h⟩ := le x.property
    refine ⟨r, s, d, hd, fun n => ?_⟩
    rw [aeval_C]
    exact h n
  | add p q hp hq =>
    obtain ⟨r, s, d, hd, h⟩ := hp
    obtain ⟨u, v, e, he, k⟩ := hq
    refine ⟨r * v + u * s, s * v, d * e, mul_ne_zero hd he, fun n => ?_⟩
    refine ⟨?_, by rw [map_mul, (h n).2, (k n).2]⟩
    simp only [map_add, map_mul, (h n).1, (h n).2, (k n).1, (k n).2]
    ring
  | mul_X p i hp =>
    obtain ⟨r, s, d, hd, h⟩ := hp
    refine ⟨r * X (Sum.inl i), s, d, hd, fun n => ?_⟩
    refine ⟨?_, (h n).2⟩
    rw [map_mul, (h n).1, aeval_X, map_mul, aeval_X, Sum.elim_inl]
    ring

/-- §7, lines 3184–3213. Freedom to vary the marks with the crystalline
matrix fixed implies independence over the field of all its entries. -/
theorem joint_algebraicIndependent [Infinite K] (m : ι → K)
    (A : Matrix (Fin 2) (Fin 2) K)
    (h : ∀ p : MvPolynomial (ι ⊕ (Fin 2 × Fin 2)) F,
      aeval (Sum.elim m (fun ij : Fin 2 × Fin 2 => A ij.1 ij.2)) p = 0 →
      ∀ n : ι → K, aeval (Sum.elim n (fun ij : Fin 2 × Fin 2 => A ij.1 ij.2)) p = 0) :
    AlgebraicIndependent (IntermediateField.adjoin F
      (Set.range (fun ij : Fin 2 × Fin 2 => A ij.1 ij.2))) m := by
  let a := fun ij : Fin 2 × Fin 2 => A ij.1 ij.2
  let L := IntermediateField.adjoin F (Set.range a)
  have vanish (p : MvPolynomial ι L) (hp : aeval m p = 0) (n : ι → K) :
      aeval n p = 0 := by
    obtain ⟨r, s, d, hd, hr⟩ := clearJoint F a p
    have hz := h r (by rw [(hr m).1, hp, zero_mul]) n
    rw [(hr n).1] at hz
    exact (mul_eq_zero.mp hz).resolve_right hd
  intro p q hpq
  apply MvPolynomial.map_injective (algebraMap L K) (algebraMap L K).injective
  apply MvPolynomial.funext
  intro n
  rw [eval_map, eval_map]
  change aeval n p = aeval n q
  exact sub_eq_zero.mp (by rw [← map_sub]; exact vanish (p - q) (by
    rw [map_sub, hpq, sub_self]) n)

end
end Q484.Crystal
