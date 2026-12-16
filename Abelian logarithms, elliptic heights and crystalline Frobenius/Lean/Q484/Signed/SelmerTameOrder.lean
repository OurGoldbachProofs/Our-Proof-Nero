import Q484.Signed.SelmerTrace
import Q484.Signed.SelmerRestrictionOrder

namespace Q484.Signed
open Module
open scoped TensorProduct

local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

set_option maxHeartbeats 1000000 in
theorem selmer_order_of_tame_trace {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : ℤ) (ha : (p : ℤ) ∣ a)
    {G M V J W Δ : Type*}
    [Group G] [AddCommGroup M] [DistribMulAction G M]
    [TopologicalSpace G] [CompactSpace G] [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M] [AddCommGroup J] [Module (PowerSeries ℤ_[p]) J] [AddCommGroup V] [Module ℤ_[p] V]
    (N : Subgroup G) [N.Normal]
    (layers localImage : ℕ → Subgroup G)
    (hd : Antitone layers) (hclosed : ∀ i, IsClosed (layers i : Set G))
    (hN : N = ⨅ i, layers i) (hinc : ∀ i, localImage i ≤ layers i)
    (hzero : ∀ i (x : M), (∀ g : localImage i, (g : G) • x = x) → x = 0)
    (ht : ∀ x : M, ∃ k : ℕ, p ^ k • x = 0)
    (S : AddSubgroup ((G → M) ⧸ (signedCoboundary G M).range))
    (B : AddSubgroup ((N → M) ⧸ (signedCoboundary N M).range))
    (X : B →+ B) (γ : G)
    (hX : ∀ (b : N → M) (hb : QuotientAddGroup.mk b ∈ B),
      (X ⟨QuotientAddGroup.mk b, hb⟩).val =
        QuotientAddGroup.mk (fun n : N => γ • b (signedConj N γ n) - b n))
    (hc : ∀ c : G → M, QuotientAddGroup.mk c ∈ S →
      ∀ g h, c (g * h) = c g + g • c h)
    (col : J →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p]) (sharp : Bool)
    [AddCommGroup W] [Module ℤ_[p] W] [Group Δ] [Fintype Δ]
    (act : Δ →* (W ≃ₗ[ℤ_[p]] W)) (res : V →ₗ[ℤ_[p]] W) (hinj : Function.Injective res)
    (fixed : ∀ g : Δ, ∀ x : V, act g (res x) = res x)
    (c₀ : W) (gen : V) (order : Fintype.card Δ = p - 1)
    (orbit : Submodule.span ℤ_[p] (Set.range (fun g => act g c₀)) = ⊤)
    (trace_c : ∑ g : Δ, act g c₀ = ((a : ℤ_[p]) - 2) • res gen)
    (pair : J → W →ₗ[ℤ_[p]] ℤ_[p])
    (specialize : ∀ j, PowerSeries.constantCoeff (col j) =
      if sharp then -(a : ℤ_[p]) * (∑ g : Δ, pair j (act g c₀)) +
        ∑ g : Δ, pair j (act g (res gen)) else -(∑ g : Δ, pair j (act g c₀)))
    (compat : ∀ (c : G → M) (h : QuotientAddGroup.mk c ∈ S),
      (∀ j : LinearMap.ker col, ∀ x, pair j.val (res x) = 0) →
        QuotientAddGroup.mk (fun n : N => c n) ∈ B)
    {A U H : Type*} [AddCommGroup A]
    [Module ℤ_[p] (A →+ AddCircle (1 : ℚ))] [Module.Finite ℤ_[p] (A →+ AddCircle (1 : ℚ))]
    [AddCommGroup U] [Module ℚ_[p] U] [FiniteDimensional ℚ_[p] U]
    [Module ℤ_[p] (S →+ AddCircle (1 : ℚ))] [Module.Finite ℤ_[p] (S →+ AddCircle (1 : ℚ))]
    [AddCommGroup H] [Module ℚ_[p] H] [FiniteDimensional ℚ_[p] H]
    (T : U →ₗ[ℚ_[p]] U) (restrictionDual : (U ⧸ LinearMap.range T) →ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] (S →+ AddCircle (1 : ℚ))))
    (lift : ((B →+ AddCircle (1 : ℚ)) ⧸ (selmerDual (AddCircle (1 : ℚ)) X).range) →
      U ⧸ LinearMap.range T)
    (compare : ∀ χ : B →+ AddCircle (1 : ℚ), ∃ ψ : S →+ AddCircle (1 : ℚ),
      (∀ (c : G → M) (h : QuotientAddGroup.mk c ∈ S) (b : B),
        b.val = QuotientAddGroup.mk (fun n : N => c n) →
        ψ ⟨QuotientAddGroup.mk c,h⟩ = χ b) ∧
      restrictionDual (lift (QuotientAddGroup.mk χ)) = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ψ)
    (i : (ℚ_[p] ⊗[ℤ_[p]] (A →+ AddCircle (1 : ℚ))) →ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] (S →+ AddCircle (1 : ℚ)))) (j : (ℚ_[p] ⊗[ℤ_[p]] (S →+ AddCircle (1 : ℚ))) →ₗ[ℚ_[p]] H) (hi : Function.Injective i)
    (hex : Function.Exact i j) (hj : Function.Surjective j)
    {ι : Type*} [Fintype ι] (e : ι → ℕ)
    (blocks : Basis (Σ i, Fin (e i)) ℚ_[p] U)
    {r : ℕ} (points : Basis (Fin r) ℚ_[p] H)
    {ξ u : PowerSeries ℤ_[p]} (hu : PowerSeries.constantCoeff u ≠ 0)
    (hξ : ξ = (∏ i, PowerSeries.X ^ e i) * u) (ho : ξ.order = r) :
    Finite A ∧ Function.Bijective restrictionDual ∧
    Function.Bijective ((LinearMap.range T).mkQ.comp (LinearMap.ker T).subtype) := by
  obtain ⟨iRes,hiRes,_,formula⟩ := selmer_trace_coinvariants hp a ha N layers localImage
    hd hclosed hN hinc hzero ht S B X γ hX hc col sharp act res hinj fixed c₀ gen
    order orbit trace_c pair specialize compat
  refine selmer_order_of_restriction T restrictionDual X iRes hiRes lift ?_
    i j hi hex hj e blocks points hu hξ ho
  intro y
  obtain ⟨χ,rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨ψ,hψ,hcmp⟩ := compare χ
  rw [hcmp]
  apply congrArg (fun f : S →+ AddCircle (1 : ℚ) => (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] f)
  apply AddMonoidHom.ext
  rintro ⟨y,hy⟩
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk_surjective y
  exact hψ c hy (iRes ⟨_,hy⟩).val (formula c hy)

end Q484.Signed

