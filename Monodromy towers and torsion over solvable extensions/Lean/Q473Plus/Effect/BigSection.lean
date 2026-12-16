import Q473Plus.Effect.CanonicalTwist
namespace Q473Plus.Effect
open Filter
variable {k S : Type} [Field k] [Field S] [Algebra k S]
    {n l m : ℕ} {ι : Type} [Finite ι]

theorem big_section (z : Fin n → S) (hz : IsTranscendenceBasis k z)
    (g : S) (hg : g ≠ 0) (hm : 0 < m)
    (H : Fin l → S) (j : Fin l) (hj : H j ≠ 0)
    (A : ι → Subalgebra k S) [∀ i, IsIntegrallyClosed (A i)] [∀ i, IsFractionRing (A i) S]
    (scale : ι → S) (reg : ∀ i, g * scale i ^ m ∈ A i)
    (forms : ∀ i q, g * z q * scale i ^ m ∈ A i) :
    ∃ a : ℕ, 0 < a ∧ ∃ s : S, s ≠ 0 ∧ ∀ i q, s * H q * scale i ^ a ∈ A i := by
  classical
  let B := Algebra.adjoin k (Set.range z)
  have : Algebra.IsAlgebraic B S := hz.isAlgebraic
  obtain ⟨c,hc,h⟩ := Algebra.IsAlgebraic.exists_integral_multiples B
    (Finset.univ.image fun q => H q / H j)
  have hint (q) : IsIntegral B ((c : S) * (H q / H j)) := by
    have aux := h _ (Finset.mem_image_of_mem
      (fun q => H q / H j) (Finset.mem_univ q))
    rw [Algebra.smul_def] at aux
    exact aux
  have clear : ∀ᶠ t : ℕ in atTop, ∀ (i : ι) (q : Fin l),
      (c : S) * (H q / H j) * (g * scale i ^ m)^t ∈ A i := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro q
    exact chart_integral z (A i) _ (reg i) (fun p => by
      rw [← mul_assoc,mul_comm (z p)]; exact forms i p) (hint q)
  obtain ⟨t,ht,ht'⟩ := (clear.and (eventually_ge_atTop 1)).exists
  refine ⟨m*t,Nat.mul_pos hm ht',(c : S) * g^t / H j,
    div_ne_zero (mul_ne_zero (fun e => hc (Subtype.ext e)) (pow_ne_zero t hg)) hj,?_⟩
  intro i q
  have e := ht i q
  rw [mul_pow] at e
  rw [pow_mul,show (c : S)*g^t/H j*H q*(scale i^m)^t =
    (c : S)*(H q/H j)*(g^t*(scale i^m)^t) by ring]
  exact e
end Q473Plus.Effect
