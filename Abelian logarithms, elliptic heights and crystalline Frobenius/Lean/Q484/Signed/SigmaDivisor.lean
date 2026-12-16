import Mathlib

namespace Q484.Signed

variable {A : Type*} [AddCommGroup A] [DecidableEq A]
  (G : AddSubgroup A) [Fintype G]

private theorem sigma_kernel_delta (Q : A) [Decidable (Q ∈ G)] :
    (∑ T : G, if Q = (T : A) then (1 : ℤ) else 0) =
      (if Q ∈ G then 1 else 0) := by
  classical
  by_cases h : Q ∈ G
  · let P : G := ⟨Q, h⟩
    have he (T : G) : Q = (T : A) ↔ P = T :=
      ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
    simp [he, h]
  · have he (T : G) : Q ≠ (T : A) := fun e => h (e.symm ▸ T.property)
    simp [he, h]

/-- Lines 3797–3801. The zero factor has coefficient zero in the
formal sum. Negation permutes the kernel, retaining both contributions
at every point of order two. -/
theorem sigma_divisor_coeff (Q : A) [Decidable (Q ∈ G)] :
    (∑ T ∈ (Finset.univ : Finset G).erase 0,
      ((if Q = (T : A) then (1 : ℤ) else 0) +
       (if Q = -(T : A) then 1 else 0) - 2 * (if Q = 0 then 1 else 0))) =
      2 * (if Q ∈ G then 1 else 0) -
        2 * (Fintype.card G : ℤ) * (if Q = 0 then 1 else 0) := by
  classical
  have hn : (∑ T : G, if Q = -(T : A) then (1 : ℤ) else 0) =
      (if Q ∈ G then 1 else 0) := by
    exact (Equiv.sum_comp (Equiv.neg G)
      (fun T : G => if Q = (T : A) then (1 : ℤ) else 0)).trans (sigma_kernel_delta G Q)
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ (0 : G)), Finset.sum_sub_distrib,
    Finset.sum_add_distrib, hn, sigma_kernel_delta G Q, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  simp only [AddSubgroup.coe_zero, neg_zero]
  ring

/-- Apply the local order homomorphism to the actual finite product.
The factors live in the multiplicative group of nonzero functions. -/
theorem sigma_product_order {M : Type*} [CommGroup M] (Q : A) [Decidable (Q ∈ G)]
    (ord : M →* Multiplicative ℤ) (l : M) (x : G → M)
    (hl : ord l = 1)
    (hx : ∀ T : G, T ≠ 0 → (ord (x T)).toAdd =
      (if Q = (T : A) then (1 : ℤ) else 0) +
      (if Q = -(T : A) then 1 else 0) - 2 * (if Q = 0 then 1 else 0)) :
    (ord (l ^ 2 * ∏ T ∈ (Finset.univ : Finset G).erase 0, x T)).toAdd =
      2 * (if Q ∈ G then 1 else 0) -
        2 * (Fintype.card G : ℤ) * (if Q = 0 then 1 else 0) := by
  classical
  rw [map_mul, map_pow, hl, one_pow, one_mul, map_prod, ← sigma_divisor_coeff G Q]
  have he (s : Finset G) : (∏ T ∈ s, ord (x T)).toAdd =
      ∑ T ∈ s, (ord (x T)).toAdd := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ← ih]
      rfl
  rw [he]
  exact Finset.sum_congr rfl fun T hT => hx T (Finset.mem_erase.mp hT).1

end Q484.Signed
