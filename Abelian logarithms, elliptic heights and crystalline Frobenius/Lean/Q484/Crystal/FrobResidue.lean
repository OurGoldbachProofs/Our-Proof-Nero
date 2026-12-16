import Q484.Crystal.FrobCofinite

namespace Q484.Crystal

open MvPolynomial

variable {G : Type*} [AddCommGroup G]

theorem frob_commute_zero (F u : AddMonoid.End G) (hu : u = 0) :
    ∃ m : ℕ, 0 < m ∧ Commute (F ^ m) u := by
  subst u
  exact ⟨1, by decide, by show F ^ 1 * 0 = 0 * F ^ 1; simp⟩

variable [Infinite G]
/-- A Frobenius-stable affine chart and an endomorphism given by rational
coordinates on the complement of finitely many points. The coordinates
need only separate points of the chart. -/
theorem frob_commute_cofinite_q {K ι : Type*} [Field K] [Fintype ι]
    (p a : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    [Algebra.IsAlgebraic (ZMod p) K]
    (F u : AddMonoid.End G) (U : Set G) (c : G → ι → K) (hc : Set.InjOn c U)
    (stable : ∀ x ∈ U, F x ∈ U)
    (frob : ∀ x ∈ U, ∀ i, c (F x) i = c x i ^ (p ^ a))
    (P Q : ι → MvPolynomial ι K)
    (good : {x | ¬ (x ∈ U ∧ ∀ i, eval (c x) (Q i) ≠ 0)}.Finite)
    (formula : ∀ x ∈ U, (∀ i, eval (c x) (Q i) ≠ 0) →
      u x ∈ U ∧ ∀ i, c (u x) i = eval (c x) (P i) / eval (c x) (Q i)) :
    ∃ m : ℕ, 0 < m ∧ Commute (F ^ m) u := by
  obtain ⟨m,hm,hp⟩ := rational_frob_descent p P Q
  have h (x : ι → K) (i : ι) :
      (eval (fun j => x j ^ ((p ^ a) ^ m)) (Q i) ≠ 0 ↔ eval x (Q i) ≠ 0) ∧
      eval (fun j => x j ^ ((p ^ a) ^ m)) (P i) / eval (fun j => x j ^ ((p ^ a) ^ m)) (Q i) =
        (eval x (P i) / eval x (Q i)) ^ ((p ^ a) ^ m) := by
    rw [← pow_mul, Nat.mul_comm a m, pow_mul]
    clear frob
    induction a with
    | zero => simp
    | succ a ih =>
      let y := fun j => x j ^ ((p ^ m) ^ a)
      have hs := hp y i
      rw [pow_succ (p ^ m)]
      simp only [pow_mul _ ((p ^ m) ^ a) (p ^ m)]
      exact ⟨hs.1.trans ih.1, hs.2.trans (congrArg (fun z : K => z ^ (p ^ m)) ih.2)⟩
  have iterate (n : ℕ) (x : G) (hx : x ∈ U) :
      (F ^ n) x ∈ U ∧ c ((F ^ n) x) = fun j => c x j ^ ((p ^ a) ^ n) := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ']
      change F ((F ^ n) x) ∈ U ∧ c (F ((F ^ n) x)) = _
      refine ⟨stable _ ih.1, ?_⟩
      funext j
      rw [frob _ ih.1, ih.2, pow_succ (p ^ a), pow_mul]
  refine ⟨m,hm,?_⟩
  change (F ^ m).comp u = u.comp (F ^ m)
  apply addHom_eq_off_finite _ _ _ good
  intro x hx
  obtain ⟨hu,hd⟩ := not_not.mp (show ¬ ¬ (x ∈ U ∧ ∀ i, eval (c x) (Q i) ≠ 0) from hx)
  obtain ⟨hFx,cf⟩ := iterate m x hu
  obtain ⟨hux,cu⟩ := formula x hu hd
  obtain ⟨hFux,cfu⟩ := iterate m _ hux
  obtain ⟨huFx,cuf⟩ := formula _ hFx (by
    rw [cf]
    exact fun i => (h (c x) i).1.mpr (hd i))
  apply hc hFux huFx
  rw [cfu]
  funext i
  rw [cu i, cuf i, cf, (h (c x) i).2]

end Q484.Crystal

