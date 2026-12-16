import Q484.Crystal.FrobDescent

namespace Q484.Crystal

open MvPolynomial

variable {G : Type*} [AddCommGroup G] [Infinite G]

/-- Choose y and x+y off the exceptional set, then cancel y. -/
theorem addHom_eq_off_finite {H : Type*} [AddCommGroup H]
    (f g : G →+ H) (bad : Set G) (hb : bad.Finite)
    (agree : ∀ x ∉ bad, f x = g x) : f = g := by
  ext x
  obtain ⟨y,hy⟩ := (hb.union (hb.image (fun z => z - x))).exists_notMem
  have h1 : y ∉ bad := fun h => hy (Or.inl h)
  have h2 : x+y ∉ bad := fun h => hy (Or.inr ⟨x+y,h,by abel⟩)
  have he := agree (x+y) h2
  rw [map_add, map_add, agree y h1] at he
  exact add_right_cancel he

/-- A Frobenius-stable affine chart and an endomorphism given by rational
coordinates on the complement of finitely many points. The coordinates
need only separate points of the chart. -/
theorem frob_commute_cofinite {K ι : Type*} [Field K] [Fintype ι]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    [Algebra.IsAlgebraic (ZMod p) K]
    (F u : AddMonoid.End G) (U : Set G) (c : G → ι → K) (hc : Set.InjOn c U)
    (stable : ∀ x ∈ U, F x ∈ U)
    (frob : ∀ x ∈ U, ∀ i, c (F x) i = c x i ^ p)
    (P Q : ι → MvPolynomial ι K)
    (good : {x | ¬ (x ∈ U ∧ ∀ i, eval (c x) (Q i) ≠ 0)}.Finite)
    (formula : ∀ x ∈ U, (∀ i, eval (c x) (Q i) ≠ 0) →
      u x ∈ U ∧ ∀ i, c (u x) i = eval (c x) (P i) / eval (c x) (Q i)) :
    ∃ m : ℕ, 0 < m ∧ Commute (F ^ m) u := by
  obtain ⟨m,hm,h⟩ := rational_frob_descent p P Q
  have iterate (n : ℕ) (x : G) (hx : x ∈ U) :
      (F ^ n) x ∈ U ∧ c ((F ^ n) x) = fun j => c x j ^ (p ^ n) := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ']
      change F ((F ^ n) x) ∈ U ∧ c (F ((F ^ n) x)) = _
      refine ⟨stable _ ih.1, ?_⟩
      funext j
      rw [frob _ ih.1, ih.2, pow_succ p, pow_mul]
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
