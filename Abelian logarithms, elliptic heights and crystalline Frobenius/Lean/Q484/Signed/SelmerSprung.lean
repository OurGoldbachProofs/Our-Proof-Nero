import Q484.Signed.SelmerGamma
import Q484.Signed.SelmerLayers
import Q484.Signed.SprungTrace
import Q484.Signed.Units

namespace Q484.Signed

local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

theorem selmer_sprung_coinvariants {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : ℤ) (ha : (p : ℤ) ∣ a)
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
    (pair : ∀ c : G → M, QuotientAddGroup.mk c ∈ S → J → V →ₗ[ℤ_[p]] ℤ_[p])
    [AddCommGroup W] [Module ℤ_[p] W] [Group Δ] [Fintype Δ]
    (act : Δ →* (W ≃ₗ[ℤ_[p]] W)) (res : V →ₗ[ℤ_[p]] W) (hinj : Function.Injective res)
    (fixed : ∀ g : Δ, ∀ x : V, act g (res x) = res x)
    (c₀ : W) (gen : V) (order : Fintype.card Δ = p - 1)
    (orbit : Submodule.span ℤ_[p] (Set.range (fun g => act g c₀)) = ⊤)
    (trace_c : ∑ g : Δ, act g c₀ = ((a : ℤ_[p]) - 2) • res gen)
    (P₀ P₁ : ∀ c : G → M, QuotientAddGroup.mk c ∈ S → J → ℤ_[p])
    (h₀ : ∀ c h j, P₀ c h j = ((p : ℤ_[p]) - 1) * pair c h j gen)
    (h₁ : ∀ c h j, P₁ c h j = ((a : ℤ_[p]) - 2) * pair c h j gen)
    (evaluate : ∀ c : G → M, QuotientAddGroup.mk c ∈ S → ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p])
    (specialize : ∀ c h j, evaluate c h (PowerSeries.constantCoeff (col j)) =
      if sharp then -(a : ℤ_[p]) * P₁ c h j + P₀ c h j else -P₁ c h j)
    (compat : ∀ (c : G → M) (h : QuotientAddGroup.mk c ∈ S),
      (∀ j : LinearMap.ker col, ∀ x, pair c h j.val x = 0) →
        QuotientAddGroup.mk (fun n : N => c n) ∈ B) :
    ∃ i : S →+ X.ker, Function.Injective i ∧
      Function.Surjective ((selmerDual (AddCircle (1 : ℚ)) i).comp
        (selmerCoinvariants (AddCircle (1 : ℚ)) X).toAddMonoidHom) ∧
      ∀ (c : G → M) (h : QuotientAddGroup.mk c ∈ S),
        (i ⟨QuotientAddGroup.mk c, h⟩).val.val =
          QuotientAddGroup.mk (fun n : N => c n) := by
  obtain ⟨hu,hw,_⟩ := signedUnits hp a ha
  have unit : IsUnit (Fintype.card Δ : ℤ_[p]) := by
    rw [order,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
    by_contra h
    have hm : (p : ℤ_[p]) - 1 ∈ IsLocalRing.maximalIdeal ℤ_[p] := h
    rw [← PadicInt.ker_toZMod] at hm
    have hzero' : PadicInt.toZMod ((p : ℤ_[p]) - 1) = 0 := hm
    simp at hzero'
  have hg := sprung_trace_generator act res hinj fixed c₀ gen (a : ℤ_[p]) orbit trace_c unit
  have hfix := signed_layer_hp N layers localImage hd hclosed hN hinc hzero p
  exact selmer_gamma_coinvariants N p hfix ht S B X γ hX hc col sharp pair gen
    (p : ℤ_[p]) (a : ℤ_[p]) P₀ P₁ h₀ h₁ hu hw evaluate specialize hg compat

end Q484.Signed
