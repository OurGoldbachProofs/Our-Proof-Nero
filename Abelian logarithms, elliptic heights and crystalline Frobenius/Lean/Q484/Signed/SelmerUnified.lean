import Q484.Signed.KummerSequence
import Q484.Signed.ElementaryCharacteristic
import Q484.Signed.SelmerKummerActual
namespace Q484.Signed
open Module
open scoped TensorProduct

local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

set_option maxHeartbeats 2000000 in
theorem selmer_arithmetic_of_characteristic {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : ℤ) (ha : (p : ℤ) ∣ a)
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
    {H T : Type*} [AddCommGroup H] [AddCommGroup T]
    (loc : (G → M) → H) (kummer : (L ⊗[ℤ] kummerPrimary p) →+ H)
    (U V₁ : ℕ → Type*) [∀ n, AddCommGroup (U n)] [∀ n, AddCommGroup (V₁ n)]
    (resLoc : ∀ n, H →+ U n) (cor : ∀ n, V₁ n →+ T)
    (proj : ∀ n, J → V₁ n) (base : J → T)
    (pairBase : T →+ H →+ AddCircle (1 : ℚ))
    (pairLayer : ∀ n, V₁ n →+ U n →+ AddCircle (1 : ℚ))
    (adj : ∀ n v h, pairLayer n v (resLoc n h) = pairBase (cor n v) h)
    (compat : ∀ n j, cor n (proj n j) = base j)
    (limitPair : ∀ c : G → M, QuotientAddGroup.mk c ∈ S →
      ∀ j, ∃ n, tate j (fun k : N => c k) = pairLayer n (proj n j) (resLoc n (loc c)))
    (kummerPair : ∀ j x n, pairBase (base j) (kummer (x ⊗ₜ[ℤ] kummerFraction p n)) =
      eval n (integral j x))
    (localCond : ∀ c : G → M, QuotientAddGroup.mk c ∈ S → loc c ∈ kummer.range)
    (awayRes : ∀ c : G → M, QuotientAddGroup.mk c ∈ S → away (fun k : N => c k))
    (cont : ∀ c : G → M, QuotientAddGroup.mk c ∈ S → Continuous c)
    (signed : ∀ b : N → M, Continuous b → (∀ g h, b (g * h) = b g + g • b h) → away b →
      (∀ j : LinearMap.ker col, tate j.val b = 0) → QuotientAddGroup.mk b ∈ B)
    {A P : Type*} [AddCommGroup A] [AddCommGroup P] [Module.Finite ℤ P]
    [Module ℤ_[p] (KummerChar A)]
    [Module ℤ_[p] (KummerChar (P ⊗[ℤ] ↥(kummerPrimary p)))]
    [Module ℤ_[p] (KummerChar S)]
    [Module ℤ_[p] (KummerChar B)]
    [Module (PowerSeries ℤ_[p]) (KummerChar B)]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) (KummerChar B)]
    [Module.Finite (PowerSeries ℤ_[p]) (KummerChar B)]

    {ξ : PowerSeries ℤ_[p]} (present : HasElementaryCharacteristic (KummerChar B) ξ)
    (pairing : ∀ (χ : KummerChar B) b,
      ((PowerSeries.X : PowerSeries ℤ_[p]) • χ) (σ b) + χ (σ b) = χ b)
    (f : (P ⊗[ℤ] ↥(kummerPrimary p)) →+ S) (g : S →+ A) (hf : Function.Injective f)
    (hex : Function.Exact f g) (hg : Function.Surjective g)
    (ho : ξ.order = Module.finrank ℤ P) :
    Finite A ∧ Finite (groupNatural (σ.toAddMonoidHom - AddMonoidHom.id B)).ker ∧
      Finite ((B ⧸ (σ.toAddMonoidHom - AddMonoidHom.id B).range) ⧸ (groupNatural (σ.toAddMonoidHom - AddMonoidHom.id B)).range) := by
  let E : Module.End ℤ_[p] (KummerChar B) :=
    { toFun := fun x => (PowerSeries.X : PowerSeries ℤ_[p]) • x
      map_add' := fun x y => smul_add _ x y
      map_smul' := fun a x => by
        rw [RingHom.id_apply]
        exact smul_comm _ _ _ }
  cases present with
  | @of_model D _ _ _ _ toModel R ξ₀ hk hcok model hξ =>
    have hR : ∀ x, R x = (PowerSeries.X : PowerSeries ℤ_[p]) • x := by
      cases model with
      | primary _ h _ _ => exact h
      | distinguished _ _ _ _ h _ _ => exact h
    exact selmer_arithmetic_of_points hp a ha N layers localImage hd hclosed hN hinc hzero ht
      S B σ γ hσ hc col sharp act res hinj fixed c₀ gen order orbit trace_c pair specialize
      inc red reductionExact hcard integral onFormal eval tate away loc kummer U V₁ resLoc cor proj base
      pairBase pairLayer adj compat limitPair kummerPair localCond awayRes cont signed
      toModel hk hcok E (fun _ => rfl) R hR model hξ pairing f g hf hex hg ho

set_option maxHeartbeats 2000000 in
theorem selmer_arithmetic_of_kummer_sequence {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : ℤ) (ha : (p : ℤ) ∣ a)
    {G M V J W Δ : Type*}
    [Group G] [AddCommGroup M] [DistribMulAction G M]
    [TopologicalSpace G] [CompactSpace G] [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M] [AddCommGroup J] [Module (PowerSeries ℤ_[p]) J] [AddCommGroup V] [Module ℤ_[p] V]
    (N : Subgroup G) [N.Normal]
    (layers localImage : ℕ → Subgroup G)
    (hd : Antitone layers) (hclosed : ∀ i, IsClosed (layers i : Set G))
    (hN : N = ⨅ i, layers i) (hinc : ∀ i, localImage i ≤ layers i)
    (hzero : ∀ i (x : M), (∀ g : localImage i, (g : G) • x = x) → x = 0)
    (S : AddSubgroup ((G → M) ⧸ (signedCoboundary G M).range))
    (B : AddSubgroup ((N → M) ⧸ (signedCoboundary N M).range))
    (σ : B ≃+ B) (γ : G)
    (hσ : ∀ (b : N → M) (hb : QuotientAddGroup.mk b ∈ B),
      (σ ⟨QuotientAddGroup.mk b, hb⟩).val =
        QuotientAddGroup.mk (fun n : N => γ • b (signedConj N γ n)))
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
    {H T : Type*} [AddCommGroup H] [AddCommGroup T]
    (loc : (G → M) → H) (kummer : (L ⊗[ℤ] kummerPrimary p) →+ H)
    (U V₁ : ℕ → Type*) [∀ n, AddCommGroup (U n)] [∀ n, AddCommGroup (V₁ n)]
    (resLoc : ∀ n, H →+ U n) (cor : ∀ n, V₁ n →+ T)
    (proj : ∀ n, J → V₁ n) (base : J → T)
    (pairBase : T →+ H →+ AddCircle (1 : ℚ))
    (pairLayer : ∀ n, V₁ n →+ U n →+ AddCircle (1 : ℚ))
    (adj : ∀ n v h, pairLayer n v (resLoc n h) = pairBase (cor n v) h)
    (compat : ∀ n j, cor n (proj n j) = base j)
    (limitPair : ∀ c : G → M, QuotientAddGroup.mk c ∈ S →
      ∀ j, ∃ n, tate j (fun k : N => c k) = pairLayer n (proj n j) (resLoc n (loc c)))
    (kummerPair : ∀ j x n, pairBase (base j) (kummer (x ⊗ₜ[ℤ] kummerFraction p n)) =
      eval n (integral j x))
    (localCond : ∀ c : G → M, QuotientAddGroup.mk c ∈ S → loc c ∈ kummer.range)
    (awayRes : ∀ c : G → M, QuotientAddGroup.mk c ∈ S → away (fun k : N => c k))
    (signed : ∀ b : N → M, Continuous b → (∀ g h, b (g * h) = b g + g • b h) → away b →
      (∀ j : LinearMap.ker col, tate j.val b = 0) → QuotientAddGroup.mk b ∈ B)
    {P E ι : Type*} [AddCommGroup P] [Module.Finite ℤ P] [AddCommGroup E]
    [DistribMulAction G E] [TopologicalSpace E] [DiscreteTopology E] [ContinuousSMul G E]
    (A : AddSubgroup ((G → E) ⧸ (signedCoboundary G E).range))
    (tors : M →+ E) (point : P →+ E)
    (tors_inj : Function.Injective tors) (point_inj : Function.Injective point)
    (equivariant : ∀ (g : G) m, tors (g • m) = g • tors m)
    (primary : ∀ y : E, y ∈ tors.range ↔ ∃ n : ℕ, p ^ n • y = 0)
    (rational : ∀ y : E, y ∈ point.range ↔ ∀ g : G, g • y = y)
    (divideAll : ∀ (n : ℕ) (z : E), ∃ y : E, p ^ n • y = z)
    {placeGroup : ι → Type*} [∀ v, Group (placeGroup v)] {placePoints : ι → Type*} [∀ v, AddCommGroup (placePoints v)]
    [∀ v, DistribMulAction (placeGroup v) (placePoints v)]
    (placeRes : ∀ v, placeGroup v →* G) (placeInc : ∀ v, E →+ placePoints v)
    (equiv : ∀ v (g : placeGroup v) x, placeInc v (placeRes v g • x) = g • placeInc v x)
    (hS : ∀ b : G → M, QuotientAddGroup.mk b ∈ S ↔
      Continuous b ∧ (∀ g h : G, b (g*h) = b g + g • b h) ∧
        kummerLocallyTrivial placeRes placeInc (fun g => tors (b g)))
    (hA : ∀ c : G → E, QuotientAddGroup.mk c ∈ A ↔
      Continuous c ∧ (∀ g h : G, c (g*h) = c g + g • c h) ∧
        kummerLocallyTrivial placeRes placeInc c ∧
        ∃ (n : ℕ) (z : E), ∀ g : G, p ^ n • c g = g • z - z)
    [Module ℤ_[p] (KummerChar A)]
    [Module ℤ_[p] (KummerChar (P ⊗[ℤ] ↥(kummerPrimary p)))]
    [Module ℤ_[p] (KummerChar S)]
    [Module ℤ_[p] (KummerChar B)]
    [Module (PowerSeries ℤ_[p]) (KummerChar B)]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) (KummerChar B)]
    [Module.Finite (PowerSeries ℤ_[p]) (KummerChar B)]

    {ξ : PowerSeries ℤ_[p]} (present : HasElementaryCharacteristic (KummerChar B) ξ)
    (pairing : ∀ (χ : KummerChar B) b,
      ((PowerSeries.X : PowerSeries ℤ_[p]) • χ) (σ b) + χ (σ b) = χ b)
    (ho : ξ.order = Module.finrank ℤ P) :
    Finite A ∧ Finite (groupNatural (σ.toAddMonoidHom - AddMonoidHom.id B)).ker ∧
      Finite ((B ⧸ (σ.toAddMonoidHom - AddMonoidHom.id B).range) ⧸ (groupNatural (σ.toAddMonoidHom - AddMonoidHom.id B)).range) := by
  obtain ⟨f, g, hf, hex, hg⟩ := kummerSequence (p := p) S A tors point tors_inj point_inj
    equivariant primary rational divideAll placeRes placeInc equiv hS hA
  have ht (m : M) : ∃ n : ℕ, p ^ n • m = 0 := by
    obtain ⟨n, hn⟩ := (primary (tors m)).mp ⟨m, rfl⟩
    exact ⟨n, tors_inj (by rw [map_nsmul, hn, map_zero])⟩
  exact selmer_arithmetic_of_characteristic hp a ha N layers localImage hd hclosed hN hinc hzero ht
    S B σ γ hσ (fun c h => ((hS c).mp h).2.1) col sharp act res hinj fixed c₀ gen order orbit trace_c
    pair specialize inc red reductionExact hcard integral onFormal eval tate away loc kummer U V₁
    resLoc cor proj base pairBase pairLayer adj compat limitPair kummerPair localCond awayRes
    (fun c h => ((hS c).mp h).1) signed present pairing f g hf hex hg ho

end Q484.Signed
