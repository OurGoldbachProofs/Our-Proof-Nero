import Q484.Signed.FormalAnnihilator

namespace Q484.Signed

/-- Check restriction one local condition at a time. A base Kummer point at
level n pairs by evaluating the integral pairing modulo p^n. -/
theorem local_tate_control {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : ℤ) (ha : (p : ℤ) ∣ a)
    {G M V J W L D : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]
    [TopologicalSpace G] [TopologicalSpace M]
    [AddCommGroup J] [Module (PowerSeries ℤ_[p]) J] [AddCommGroup V] [Module ℤ_[p] V]
    [AddCommGroup W] [Module ℤ_[p] W] [AddCommGroup L] [AddCommGroup D] [Fintype D]
    (N : Subgroup G)
    (S : AddSubgroup ((G → M) ⧸ (signedCoboundary G M).range))
    (B : AddSubgroup ((N → M) ⧸ (signedCoboundary N M).range))
    (hc : ∀ c : G → M, QuotientAddGroup.mk c ∈ S →
      ∀ g h, c (g * h) = c g + g • c h)
    (col : J →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    (res : V →ₗ[ℤ_[p]] W) (pair : J → W →ₗ[ℤ_[p]] ℤ_[p])
    (inc : V →+ L) (red : L →+ D) (hex : Function.Exact inc red)
    (hcard : (Fintype.card D : ℤ) = (p : ℤ) + 1 - a)
    (integral : J → L →+ ℤ_[p])
    (onFormal : ∀ j v, integral j (inc v) = pair j (res v))
    (eval : ℕ → ℤ_[p] →+ AddCircle (1 : ℚ))
    (tate : J → (N → M) → AddCircle (1 : ℚ)) (away : (N → M) → Prop)
    (localKummer : ∀ c : G → M, QuotientAddGroup.mk c ∈ S →
      ∃ (x : L) (n : ℕ), ∀ j, tate j (fun k : N => c k) = eval n (integral j x))
    (awayRes : ∀ c : G → M, QuotientAddGroup.mk c ∈ S → away (fun k : N => c k))
    (cont : ∀ c : G → M, QuotientAddGroup.mk c ∈ S → Continuous c)
    (signed : ∀ b : N → M, Continuous b → (∀ g h, b (g * h) = b g + g • b h) → away b →
      (∀ j : LinearMap.ker col, tate j.val b = 0) → QuotientAddGroup.mk b ∈ B) :
    ∀ (c : G → M) (_h : QuotientAddGroup.mk c ∈ S),
      (∀ j : LinearMap.ker col, ∀ x, pair j.val (res x) = 0) →
        QuotientAddGroup.mk (fun n : N => c n) ∈ B := by
  intro c h rann
  refine signed _ ((cont c h).comp continuous_subtype_val) (fun g k => hc c h g k) (awayRes c h) ?_
  obtain ⟨x,n,hx⟩ := localKummer c h
  intro j
  rw [hx, formal_annihilator hp a ha inc red hex hcard (integral j.val)
    (fun v => (onFormal j.val v).trans (rann j v)) x, map_zero]

end Q484.Signed

