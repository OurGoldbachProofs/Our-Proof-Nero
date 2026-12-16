import Q473Plus.Effect.TwistCompact
namespace Q473Plus.Effect
open Filter
open scoped Pointwise
variable {K S : Type} [Field K] [Field S] [Algebra K S]

theorem ratio_clearing (V : Submodule K S) {x : S} (hx : x ∈ V) (hn : x ≠ 0)
    {y : S} (hy : y ∈ Algebra.adjoin K ((fun z => z / x) '' (V : Set S))) :
    ∀ᶠ k : ℕ in atTop, y * x^k ∈ V^k := by
  have xp (k : ℕ) : x^k ∈ V^k := by
    induction k with
    | zero => rw [pow_zero,pow_zero]; exact ⟨1,by simp⟩
    | succ k ih => rw [pow_succ,pow_succ]; exact Submodule.mul_mem_mul ih hx
  induction hy using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨z,hz,rfl⟩ := hz
    filter_upwards [eventually_ge_atTop 1] with k hk
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add x,pow_one,← mul_assoc,div_mul_cancel₀ _ hn,pow_add,pow_one]
    exact Submodule.mul_mem_mul hz (xp r)
  | algebraMap r =>
    exact Eventually.of_forall fun k => by
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (xp k)
  | add a b _ _ ha hb =>
    filter_upwards [ha,hb] with k h g
    rw [add_mul]
    exact Submodule.add_mem _ h g
  | mul a b _ _ ha hb =>
    obtain ⟨m,hm⟩ := eventually_atTop.mp ha
    obtain ⟨n,hn'⟩ := eventually_atTop.mp hb
    filter_upwards [eventually_ge_atTop (m+n)] with k hk
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_assoc,pow_add x,pow_add V,mul_mul_mul_comm]
    exact Submodule.mul_mem_mul (hm m le_rfl) (hn' (n+r) (Nat.le_add_right _ _))

theorem homogeneous_clearing (V : Submodule K S) {x : S} (hx : x ∈ V) (hn : x ≠ 0)
    (y : S) (d : ℕ) (hy : y / x^d ∈ Algebra.adjoin K ((fun z => z / x) '' (V : Set S))) :
    ∀ᶠ k : ℕ in atTop, y * x^k ∈ V^(d+k) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (ratio_clearing V hx hn hy)
  filter_upwards [eventually_ge_atTop m] with k hk
  have h := hm (d+k) (by omega)
  rw [pow_add x,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hn)] at h
  exact h

theorem common_clear {l : ℕ} (V : Submodule K S) (x : Fin l → S)
    (hx : ∀ j, x j ∈ V) (hn : ∀ j, x j ≠ 0) (y : S) (d : ℕ)
    (reg : ∀ j, y / x j^d ∈ Algebra.adjoin K ((fun z => z / x j) '' (V : Set S))) :
    ∃ k : ℕ, ∀ j, ∀ z ∈ Submodule.span K {y}, z * x j^k ∈ V^(d+k) := by
  have h : ∀ᶠ k : ℕ in atTop, ∀ j, y * x j^k ∈ V^(d+k) :=
    eventually_all.mpr fun j => homogeneous_clearing V (hx j) (hn j) y d (reg j)
  obtain ⟨k,hk⟩ := h.exists
  refine ⟨k,fun j z hz => ?_⟩
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ _ (hk j)
end Q473Plus.Effect
