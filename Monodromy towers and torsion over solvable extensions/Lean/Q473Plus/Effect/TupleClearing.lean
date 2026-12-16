import Q473Plus.Effect.TupleTwists
namespace Q473Plus.Effect
open Filter
variable {k S J : Type} [Field k] [Field S] [Algebra k S] [Finite J]
    (A : J → Subalgebra k S) (h t : J → Sˣ)

theorem tuple_clearing
    (ratios : ∀ j q, (h q : S) / (h j : S) ∈ A q)
    (overlap : ∀ j q, (t j : S) / (t q : S) ∈
      Algebra.adjoin k (insert (((h q : S) / (h j : S))⁻¹) (A q : Set S))) :
    ∀ j, ∃ b : ℕ, ∀ q, ((t j : S) / (h j : S)^b) *
      ((h q : S)^b / (t q : S)) ∈ A q := by
  intro j
  have clear (q) : ∀ᶠ b : ℕ in atTop, ((t j : S) / (h j : S)^b) *
      ((h q : S)^b / (t q : S)) ∈ A q := by
    let u := (h q : S) / (h j : S)
    have hu : u ∈ A q := ratios j q
    have hn : u ≠ 0 := div_ne_zero (Units.ne_zero _) (Units.ne_zero _)
    have aux : ∀ x ∈ Algebra.adjoin k (insert u⁻¹ (A q : Set S)),
        ∀ᶠ b : ℕ in atTop, x * u^b ∈ A q := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with e|e
        · subst x
          filter_upwards [eventually_ge_atTop 1] with b hb
          obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hb
          rw [pow_add,pow_one,← mul_assoc,inv_mul_cancel₀ hn,one_mul]
          exact (A q).pow_mem hu _
        exact Eventually.of_forall fun b => (A q).mul_mem e ((A q).pow_mem hu _)
      | algebraMap c =>
        exact Eventually.of_forall fun _ => (A q).mul_mem ((A q).algebraMap_mem c) ((A q).pow_mem hu _)
      | add x y _ _ hx hy =>
        filter_upwards [hx,hy] with b h₁ h₂
        rw [add_mul]
        exact (A q).add_mem h₁ h₂
      | mul x y _ _ hx hy =>
        obtain ⟨m,hm⟩ := eventually_atTop.mp hx
        obtain ⟨n,hn'⟩ := eventually_atTop.mp hy
        filter_upwards [eventually_ge_atTop (m+n)] with b hb
        obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hb
        rw [Nat.add_assoc,pow_add,mul_mul_mul_comm]
        exact (A q).mul_mem (hm m le_rfl) (hn' _ (Nat.le_add_right _ _))
    filter_upwards [aux _ (overlap j q)] with b hb
    unfold u at hb
    rw [div_pow] at hb
    convert hb using 1
    ring
  exact (eventually_all.mpr clear).exists
end Q473Plus.Effect
