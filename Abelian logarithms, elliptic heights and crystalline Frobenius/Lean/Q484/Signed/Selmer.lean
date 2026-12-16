import Mathlib

namespace Q484.Signed

open Module

/- Lines 3665–3688. The local conditions and inflation–restriction
   supply the injection. After duality and rationalization it gives
   the surjection below. The Kummer sequence supplies the dimension. -/
theorem selmer_order_converse (r sha d : ℕ) (o : ℕ∞)
    (h : r + sha ≤ d) (hd : (d : ℕ∞) ≤ o) (he : o = r) :
    sha = 0 ∧ d = r := by
  rw [he] at hd
  have : d ≤ r := by exact_mod_cast hd
  omega

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem selmer_dual_bound (T : V →ₗ[K] V)
    (restrictionDual : (V ⧸ LinearMap.range T) →ₗ[K] W)
    (hs : Function.Surjective restrictionDual) (r sha : ℕ)
    (hk : finrank K W = r + sha) :
    r + sha ≤ finrank K (V ⧸ LinearMap.range T) ∧
    finrank K (V ⧸ LinearMap.range T) ≤ finrank K V := by
  rw [← hk]
  exact ⟨LinearMap.finrank_le_finrank_of_surjective hs,
    LinearMap.finrank_le_finrank_of_surjective (LinearMap.range T).mkQ_surjective⟩

theorem elementary_exponents_one {ι : Type*} [Fintype ι] (e : ι → ℕ)
    (hp : ∀ i, 1 ≤ e i) (he : ∑ i, e i = Fintype.card ι) :
    ∀ i, e i = 1 := by
  intro i
  by_contra hn
  have hlt : (∑ _j : ι, (1 : ℕ)) < ∑ j, e j :=
    Finset.sum_lt_sum (fun j _ => hp j)
      ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hp i) (Ne.symm hn)⟩
  simp [he] at hlt

/- Lines 3684–3689. On the rational X-primary part, T is multiplication
   by X. Its full vector-space dimension computes the localized length. -/
theorem signed_kernel_to_quotient (T : V →ₗ[K] V)
    (h : finrank K (V ⧸ LinearMap.range T) = finrank K V) :
    Function.Bijective ((LinearMap.range T).mkQ.comp (LinearMap.ker T).subtype) := by
  have hd := (LinearMap.range T).finrank_quotient_add_finrank
  rw [h] at hd
  have hz : finrank K (LinearMap.range T) = 0 := by omega
  have hb : LinearMap.range T = ⊥ := Submodule.finrank_eq_zero.mp hz
  have ht : ∀ x, T x = 0 := by
    intro x
    have hm : T x ∈ LinearMap.range T := ⟨x, rfl⟩
    rwa [hb, Submodule.mem_bot] at hm
  constructor
  · intro x y hxy
    apply Subtype.ext
    have hm : (x : V) - (y : V) ∈ LinearMap.range T := by
      apply (Submodule.Quotient.eq _).mp
      exact hxy
    rw [hb, Submodule.mem_bot] at hm
    exact sub_eq_zero.mp hm
  · intro y
    obtain ⟨x, hx⟩ := (LinearMap.range T).mkQ_surjective y
    exact ⟨⟨x, ht x⟩, hx⟩

end Q484.Signed
