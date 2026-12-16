import Q484.Signed.SelmerSprung

namespace Q484.Signed

local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

theorem selmer_trace_coinvariants {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : ℤ) (ha : (p : ℤ) ∣ a)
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
        QuotientAddGroup.mk (fun n : N => c n) ∈ B) :
    ∃ i : S →+ X.ker, Function.Injective i ∧
      Function.Surjective ((selmerDual (AddCircle (1 : ℚ)) i).comp
        (selmerCoinvariants (AddCircle (1 : ℚ)) X).toAddMonoidHom) ∧
      ∀ (c : G → M) (h : QuotientAddGroup.mk c ∈ S),
        (i ⟨QuotientAddGroup.mk c, h⟩).val.val =
          QuotientAddGroup.mk (fun n : N => c n) := by
  refine selmer_sprung_coinvariants hp a ha N layers localImage hd hclosed hN hinc hzero
    ht S B X γ hX hc col sharp (fun _ _ j => (pair j).comp res) act res hinj fixed c₀ gen
    order orbit trace_c (fun _ _ j => ∑ g : Δ, pair j (act g (res gen)))
    (fun _ _ j => ∑ g : Δ, pair j (act g c₀)) ?_ ?_
    (fun _ _ => LinearMap.id) (fun _ _ => specialize) compat
  · intro c h j
    simp only [fixed,Finset.sum_const,Finset.card_univ,order,LinearMap.comp_apply]
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p],Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one,smul_eq_mul]
  · intro c h j
    rw [← map_sum,trace_c,map_smul,smul_eq_mul,LinearMap.comp_apply]

end Q484.Signed
