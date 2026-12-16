import Q484.Signed.SelmerEquiv
import Q484.Signed.TateDirect
import Q484.Signed.TateLimitKummer
namespace Q484.Signed
open Module
open scoped TensorProduct

local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

set_option maxHeartbeats 4000000 in
theorem selmer_arithmetic_with_direct_tate {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : ℤ) (ha : (p : ℤ) ∣ a)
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
    (away : (N → M) → Prop)
    {H : Type*} [AddCommGroup H]
    {U V₁ : ℕ → Type*} [∀ n, AddCommGroup (U n)] [∀ n, AddCommGroup (V₁ n)]
    (up : ∀ n m, n ≤ m → U n →+ U m) [DirectedSystem U (up · · ·)]
    (down : ∀ n, V₁ (n+1) →+ V₁ n) (proj : ∀ n, J →+ V₁ n)
    (f : ∀ n, V₁ n →+ U n →+ ZMod (p ^ n))
    (adj : ∀ n t u, f (n+1) t (up n (n+1) (Nat.le_succ n) u) =
      ↑(p * (f n (down n t) u).val))
    (compat : ∀ n j, down n (proj (n+1) j) = proj n j)
    (loc : (G → M) → H) (locInf : (N → M) → DirectLimit U up)
    (kummer : (L ⊗[ℤ] kummerPrimary p) →+ H) (locRes : H →+ DirectLimit U up)
    (resK : ∀ n, L →+ U n)
    (hr : ∀ c : G → M, QuotientAddGroup.mk c ∈ S →
      locInf (fun k : N => c k) = locRes (loc c))
    (hfrac : ∀ x n, locRes (kummer (x ⊗ₜ[ℤ] kummerFraction p n)) = tateInc up n (resK n x))
    (hk : ∀ n j x, f n (proj n j) (resK n x) = PadicInt.toZModPow n (integral j x))
    (localCond : ∀ c : G → M, QuotientAddGroup.mk c ∈ S → loc c ∈ kummer.range)
    (awayRes : ∀ c : G → M, QuotientAddGroup.mk c ∈ S → away (fun k : N => c k))
    (signed : ∀ b : N → M, Continuous b → (∀ g h, b (g * h) = b g + g • b h) → away b →
      (∀ n u, tateInc up n u = locInf b →
        ∀ j : LinearMap.ker col, f n (proj n j.val) u = 0) → QuotientAddGroup.mk b ∈ B)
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
    (Finite A ∧ Finite (groupNatural (σ.toAddMonoidHom - AddMonoidHom.id B)).ker ∧
      Finite ((B ⧸ (σ.toAddMonoidHom - AddMonoidHom.id B).range) ⧸ (groupNatural (σ.toAddMonoidHom - AddMonoidHom.id B)).range)) ∧
    ∀ (I : Ideal (PowerSeries ℤ_[p])) [I.IsPrime], I = Ideal.span {PowerSeries.X} →
      Nonempty ((Localization I.primeCompl ⊗[PowerSeries ℤ_[p]] KummerChar B)
        ≃ₗ[Localization I.primeCompl] (Fin (Module.finrank ℤ P) → Localization I.primeCompl ⧸
          Ideal.span {algebraMap (PowerSeries ℤ_[p]) (Localization I.primeCompl) PowerSeries.X})) := by
  obtain ⟨tate, ht, _⟩ := tateLimitKummer p N S up down proj (tateInc up) f
    (fun _ u => DirectedSystem.map_self' up u)
    (fun _ _ h u => (DirectedSystem.map_map' up h (Nat.le_succ _) u).symm)
    adj compat (tateInc_coherent up) (tateInc_cover up) (tateInc_eventual up)
    integral loc locInf kummer locRes resK hr hfrac hk localCond
  let basePair : J →+ H →+ AddCircle (1 : ℚ) :=
    { toFun := fun j => (tate j).comp locRes
      map_zero' := by ext x; simp
      map_add' := by intro i j; ext x; simp }
  refine selmer_arithmetic_with_local_equiv hp a ha N layers localImage hd hclosed hN hinc
    hzero S B σ γ hσ col sharp act res hinj fixed c₀ gen order orbit trace_c pair specialize
    inc red reductionExact hcard integral onFormal (kummerEval p) (fun j b => tate j (locInf b))
    away loc kummer (fun _ => H) (fun _ => J) (fun _ => AddMonoidHom.id H)
    (fun _ => AddMonoidHom.id J) (fun _ j => j) id basePair (fun _ => basePair)
    (fun _ _ _ => rfl) (fun _ _ => rfl) ?_ ?_ localCond awayRes ?_ A tors point
    tors_inj point_inj equivariant primary rational divideAll placeRes placeInc equiv hS hA
    present pairing ho
  · intro c hc j
    exact ⟨0, congrArg (tate j) (hr c hc)⟩
  · intro j x n
    change tate j (locRes (kummer (x ⊗ₜ[ℤ] kummerFraction p n))) = _
    rw [hfrac, ht]
    change kummerCircle p n (f n (proj n j) (resK n x)) = _
    rw [hk]
    rfl
  · intro b hc hz ha' hann
    apply signed b hc hz ha'
    intro n u hu j
    have he := hann j
    change tate j.val (locInf b) = 0 at he
    rw [← hu, ht] at he
    apply kummerNormalize_injective p n
    rw [map_zero]
    exact Subtype.ext he

end Q484.Signed
