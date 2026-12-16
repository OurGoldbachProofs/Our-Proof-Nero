import Q484.Crystal.VerschiebungDegree
import Q484.Crystal.VerschiebungScalar
import Q484.Crystal.FrobParameter

namespace Q484.Crystal

theorem no_separable_multiple {k L : Type*} [Field k] [Field L] [Algebra (RatFunc k) L]
    {p : ℕ} [Fact p.Prime] [CharP k p]
    (j : ℕ → L) (hj : j 0 = algebraMap (RatFunc k) L RatFunc.X)
    (twist : ∀ n, j (n+1) ^ p = j n)
    (Sep : ℕ → ℕ → Prop)
    (step : ∀ n d, 0 < d → Sep n d → p ∣ d → Sep (n+1) (d/p))
    (descent : ∀ n d, 0 < d → Sep n d → ¬ p ∣ d → IsSeparable (RatFunc k) (j n))
    {d : ℕ} (hd : 0 < d) (h : Sep 0 d) : ¬ p ∣ d := by
  intro hdiv
  obtain ⟨a,r,ha,hr,_,hpr,hs⟩ := verschiebung_degree (Fact.out : p.Prime) Sep step hd h hdiv
  have e (n : ℕ) : j n ^ (p^n) = algebraMap (RatFunc k) L RatFunc.X := by
    induction n with
    | zero => simpa using hj
    | succ n ih => rw [pow_succ',pow_mul,twist,ih]
  exact frobParameter_not_separable ha (e a) (descent a r hr hs hpr)

/-- For a map killing the p-points, first factor through V. If the
remaining map is inseparable it factors through F, and F V = [p].
Otherwise its composite with V has separable degree divisible by p. -/
theorem scalar_via_verschiebung {k L O M D : Type*} [Field k] [Field L]
    [Algebra (RatFunc k) L] [Ring O] [Module.Free ℤ O] [AddCommGroup M]
    {p : ℕ} [Fact p.Prime] [CharP k p]
    (j : ℕ → L) (hj : j 0 = algebraMap (RatFunc k) L RatFunc.X)
    (twist : ∀ n, j (n+1) ^ p = j n)
    (Sep : ℕ → ℕ → Prop)
    (step : ∀ n d, 0 < d → Sep n d → p ∣ d → Sep (n+1) (d/p))
    (descent : ∀ n d, 0 < d → Sep n d → ¬ p ∣ d → IsSeparable (RatFunc k) (j n))
    (act : O →+* AddMonoid.End M) (t : M) (ht : ∀ z : M, ∃ a : ℤ, a • t = z)
    (compV : D → O) (compF : O → D) (fv : ∀ y, compV (compF y) = p • y)
    (factor : ∀ x : O, act x = 0 → ∃ δ, compV δ = x)
    (sep : D → Prop) (insep : ∀ δ, ¬ sep δ → ∃ y, compF y = δ)
    (degree : ∀ δ, compV δ ≠ 0 → sep δ → ∃ e : ℕ, 0 < e ∧ Sep 0 (p*e))
    (x : O) : ∃ m : ℤ, x = (m : O) := by
  refine verschiebung_scalar p (Fact.out : p.Prime).one_lt act t ht ?_ x
  intro u h0 hu
  obtain ⟨δ,rfl⟩ := factor u h0
  by_cases hs : sep δ
  · obtain ⟨e,he,hd⟩ := degree δ hu hs
    exact (no_separable_multiple j hj twist Sep step descent
      (Nat.mul_pos (Fact.out : p.Prime).pos he) hd (dvd_mul_right p e)).elim
  obtain ⟨y,rfl⟩ := insep δ hs
  exact ⟨y,fv y⟩

end Q484.Crystal
