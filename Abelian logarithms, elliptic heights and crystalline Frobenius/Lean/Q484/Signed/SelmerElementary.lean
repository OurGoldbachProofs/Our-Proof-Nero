import Q484.Signed.ElementaryModel
import Q484.Signed.CharacteristicReplace
import Q484.Signed.ForwardGenerator

namespace Q484.Signed
open Module
open scoped TensorProduct

local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

set_option maxHeartbeats 2000000 in
theorem selmer_arithmetic_of_elementary {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : ℤ) (ha : (p : ℤ) ∣ a)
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
    (σ : B ≃+ B) (γ : G)
    (hσ : ∀ (b : N → M) (hb : QuotientAddGroup.mk b ∈ B),
      (σ ⟨QuotientAddGroup.mk b, hb⟩).val =
        QuotientAddGroup.mk (fun n : N => γ • b (signedConj N γ n)))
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
    [Module ℤ_[p] (KummerChar S)]
    [Module ℤ_[p] (KummerChar B)]
    [Module (PowerSeries ℤ_[p]) (KummerChar B)]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) (KummerChar B)]
    [Module.Finite (PowerSeries ℤ_[p]) (KummerChar B)]

    {D₀ : Type*} [AddCommGroup D₀] [Module ℤ_[p] D₀] [Module (PowerSeries ℤ_[p]) D₀]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) D₀]
    (toModel : KummerChar B →ₗ[PowerSeries ℤ_[p]] D₀)
    (hk : Finite (LinearMap.ker toModel)) (hcok : Finite (D₀ ⧸ LinearMap.range toModel))
    (E : Module.End ℤ_[p] (KummerChar B)) (hE : ∀ x, E x = (PowerSeries.X : PowerSeries ℤ_[p]) • x)
    (R : Module.End ℤ_[p] D₀) (hR : ∀ x, R x = (PowerSeries.X : PowerSeries ℤ_[p]) • x)
    {ξ ξ₀ : PowerSeries ℤ_[p]} (model : ElementaryModel p R ξ₀) (hξ : Associated ξ ξ₀)
    (pairing : ∀ χ b, E χ (σ b) + χ (σ b) = χ b)
    (f : C →+ S) (g : S →+ A) (hf : Function.Injective f)
    (hex : Function.Exact f g) (hg : Function.Surjective g)
    {r : ℕ} (points : Basis (Fin r) ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] KummerChar C))
    (ho : ξ.order = r) :
    Finite A ∧ Finite (groupNatural (σ.toAddMonoidHom - AddMonoidHom.id B)).ker ∧
      Finite ((B ⧸ (σ.toAddMonoidHom - AddMonoidHom.id B).range) ⧸ (groupNatural (σ.toAddMonoidHom - AddMonoidHom.id B)).range) := by
  let data := SignedCharacteristic.ofElementary toModel hk hcok E hE R hR model
  obtain ⟨hA,hfin⟩ := selmer_arithmetic_of_integral hp a ha N layers localImage hd hclosed hN hinc hzero ht
    S B σ γ hσ hc col sharp act res hinj fixed c₀ gen order orbit trace_c pair specialize
    inc red reductionExact hcard integral onFormal eval tate away localKummer awayRes cont signed
    (data.replace ξ hξ) pairing f g hf hex hg points ho
  exact ⟨hA, discrete_forward_finite σ hfin⟩

end Q484.Signed

