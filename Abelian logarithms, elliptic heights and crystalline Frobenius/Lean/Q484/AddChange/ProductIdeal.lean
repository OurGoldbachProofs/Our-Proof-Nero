import Q484.Readout.JetClears

namespace Q484.AddChange
open Q484.Smooth Q484.Readout
open scoped NumberField

variable {L X : Type} [Field L] [NumberField L]

private theorem product_exact (I J : Ideal (𝓞 L)) (s : Finset X) (f : X → L) (k : X → ℕ)
    (hf : ∀ x ∈ s, IdealClears (I * J ^ k x * factorialIdeal (k x)) (f x)) :
    IdealClears (I ^ s.card * J ^ (∑ x ∈ s, k x) * factorialIdeal (∑ x ∈ s, k x))
      (∏ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro r _
    exact ⟨r, by simp⟩
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, Finset.card_insert_of_notMem hx,
      pow_succ, pow_add]
    refine ((hf x (Finset.mem_insert_self x s)).mul
      (ih (fun y hy => hf y (Finset.mem_insert_of_mem hy)))).restrict ?_
    apply le_trans (Ideal.mul_mono le_rfl (factorialIdeal_add_le _ _))
    exact le_of_eq (by ac_rfl)

/-- One denominator for a finite product, uniform in the number of factors
and their total jet order. -/
theorem product_ideal (I J : Ideal (𝓞 L)) (s : Finset X) (f : X → L) (k : X → ℕ)
    (hf : ∀ x ∈ s, IdealClears (I * J ^ k x * factorialIdeal (k x)) (f x))
    (D A : ℕ) (hd : s.card ≤ D) (ha : (∑ x ∈ s, k x) ≤ A) :
    IdealClears (I ^ D * J ^ A * factorialIdeal A) (∏ x ∈ s, f x) :=
  (product_exact I J s f k hf).restrict (Ideal.mul_mono
    (Ideal.mul_mono (Ideal.pow_le_pow_right hd) (Ideal.pow_le_pow_right ha))
    (factorialIdeal_anti ha))

end Q484.AddChange
