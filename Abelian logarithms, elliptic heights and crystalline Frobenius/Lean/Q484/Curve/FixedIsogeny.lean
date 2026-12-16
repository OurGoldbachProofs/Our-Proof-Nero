import Q484.Rank.Milne

namespace Q484.Curve

theorem fixedIsogeny {G X Y U V : Type*} [Group G]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup U] [AddCommGroup V]
    [DistribMulAction G X] [DistribMulAction G Y]
    (i : U →+ X) (j : V →+ Y) (hi : Function.Injective i) (hj : Function.Injective j)
    (fixed : ∀ x, x ∈ i.range ↔ ∀ g : G, g • x = x)
    (defined : ∀ v (g : G), g • j v = j v)
    (f : X →+ Y) (p : U →+ V)
    (sq : ∀ u, f (i u) = j (p u))
    (equiv : ∀ (g : G) x, f (g • x) = g • f x)
    (surj : Function.Surjective f) [Finite f.ker] :
    ∃ (q : V →+ U) (N : ℕ), 0 < N ∧ (∀ u, q (p u) = N • u) ∧
      ∀ v, p (q v) = N • v := by
  obtain ⟨N,t,hN,ht⟩ := Q484.Rank.inverse_multiple f surj
  have stable (v : V) : ∃ u, i u = t (j v) := by
    apply (fixed _).mpr
    intro g
    obtain ⟨x,hx⟩ := surj (j v)
    have h : f (g • x) = j v := by rw [equiv,hx,defined]
    calc
      g • t (j v) = g • (N • x) := by rw [← hx,ht]
      _ = N • (g • x) := by rw [smul_comm]
      _ = t (j v) := by rw [← h,ht]
  choose a ha using stable
  let q : V →+ U := {
    toFun := a
    map_zero' := hi (by rw [ha,map_zero,map_zero,map_zero])
    map_add' := fun u v => hi (by rw [ha,map_add,map_add,map_add,ha,ha]) }
  have hq (v : V) : i (q v) = t (j v) := ha v
  refine ⟨q,N,hN,fun u => hi ?_,fun v => hj ?_⟩
  · rw [hq,← sq,ht,map_nsmul]
  · rw [← sq,hq,map_nsmul]
    obtain ⟨x,hx⟩ := surj (j v)
    rw [← hx,ht,map_nsmul]

end Q484.Curve
