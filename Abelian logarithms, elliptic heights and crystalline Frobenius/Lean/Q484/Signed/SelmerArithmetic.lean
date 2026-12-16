import Q484.Signed.SelmerTruncated
import Q484.Signed.LocalTateControl
import Q484.Signed.AugmentationFinite

namespace Q484.Signed
open Module
open scoped TensorProduct

local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

set_option maxHeartbeats 2000000 in
theorem selmer_arithmetic_of_order {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : ℤ) (ha : (p : ℤ) ∣ a)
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
    {L D : Type*} [AddCommGroup L] [AddCommGroup D] [Fintype D]
    (inc : V →+ L) (red : L →+ D) (reductionExact : Function.Exact inc red)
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
      (∀ j : LinearMap.ker col, tate j.val b = 0) → QuotientAddGroup.mk b ∈ B)
    {A C : Type*} [AddCommGroup A] [AddCommGroup C]
    [Module ℤ_[p] (KummerChar A)]
    [Module ℤ_[p] (KummerChar C)] [Module.Finite ℤ_[p] (KummerChar C)]
    [Module ℤ_[p] (KummerChar S)] [Module.Finite ℤ_[p] (KummerChar S)]
    [Module ℤ_[p] (dualCoinv X)]
    {ι : Type*} [Fintype ι] (e : ι → ℕ)
    [Module ℤ_[p] (KummerChar B)]
    (E : Module.End ℤ_[p] (KummerChar B))
    [Module (PowerSeries ℤ_[p]) (KummerChar B)]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) (KummerChar B)]
    [Module.Finite (PowerSeries ℤ_[p]) (KummerChar B)]
    (actionX : ∀ x, E x = (PowerSeries.X : PowerSeries ℤ_[p]) • x)
    (π : KummerChar B →ₗ[ℤ_[p]] dualCoinv X)
    (hE : ∀ χ, E χ = χ.comp X) (hπ : ∀ χ, π χ = QuotientAddGroup.mk χ)
    {Y : Type*} [AddCommGroup Y] [Module ℚ_[p] Y]
    (R : Module.End ℚ_[p] Y) (hR : Function.Bijective R)
    (decomp : (ℚ_[p] ⊗[ℤ_[p]] KummerChar B) ≃ₗ[ℚ_[p]] localFactors ℚ_[p] e × Y)
    (action : ∀ x, decomp ((E.baseChange ℚ_[p]) x) =
      (localFactorX ℚ_[p] e (decomp x).1, R (decomp x).2))
    (f : C →+ S) (g : S →+ A) (hf : Function.Injective f)
    (hex : Function.Exact f g) (hg : Function.Surjective g)
    {r : ℕ} (points : Basis (Fin r) ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] KummerChar C))
    {ξ den b : PowerSeries ℤ_[p]} (hden : PowerSeries.constantCoeff den ≠ 0)
    (hb : PowerSeries.constantCoeff b ≠ 0)
    (hξ : den * ξ = (∏ i, PowerSeries.X ^ e i) * b) (ho : ξ.order = r) :
    Finite A ∧ (∀ i, e i ≤ 1) ∧ Finite (groupNatural X).ker ∧
      Finite ((B ⧸ X.range) ⧸ (groupNatural X).range) := by
  obtain ⟨hk,hq⟩ := augmentationFinite p E actionX
  have hloc := local_tate_control hp a ha N S B hc col res pair inc red reductionExact hcard
    integral onFormal eval tate away localKummer awayRes cont signed
  exact selmer_truncated_of_order hp a ha N layers localImage hd hclosed hN hinc hzero ht
    S B X γ hX hc col sharp act res hinj fixed c₀ gen order orbit trace_c pair specialize hloc
    e E π hE hπ R hR decomp action f g hf hex hg points hden hb hξ ho

end Q484.Signed
