import Q484.Signed.SelmerRationalPlaces
import Q484.Signed.KummerRationalContinuous
import Q484.Signed.KummerTowerRestriction
import Q484.Signed.KummerRationalPlaces
import Q484.Signed.KummerPadicDivision
import Q484.Signed.SelmerLayerRestriction
import Q484.Signed.KummerFiniteLayers
import Q484.Signed.KummerCompatible
import Q484.Signed.KummerLocalDivision
import Q484.Signed.KummerCanonicalPlaces
import Q484.Signed.SelmerActualTate
namespace Q484.Signed
open Q484.Height Q484.Geometry WeierstrassCurve.Affine
open scoped TensorProduct CategoryTheory.MonObj Classical
local notation "Ω" => AlgebraicClosure ℚ
local notation "G" => (Ω ≃ₐ[ℚ] Ω)
local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

set_option maxHeartbeats 14000000 in
theorem selmer_rational_tower_row {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : ℤ) (ha : (p : ℤ) ∣ a)
    [DecidableEq Ω] (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
    [TopologicalSpace (Point (Wq.baseChange Ω))] [DiscreteTopology (Point (Wq.baseChange Ω))]
    (variety : AbelianVariety ℚ) (t : geometricPointComparison variety Wq)
    (milne : variety.MilneFiniteFlat) (pl : RationalLocalData)
    (tp : variety.pointsOver (AlgebraicClosure ℚ_[p]) ≃+ Point (Wq.baseChange (AlgebraicClosure ℚ_[p]))) :
    let E := Point (Wq.baseChange Ω)
    let M := ↥(galoisPrimary p E)
    letI := weierstrassAction Wq Ω
    letI := galoisPrimaryAction p E G
    ∀
    {V J W Δ : Type*}
    
     [AddCommGroup J] [Module (PowerSeries ℤ_[p]) J] [AddCommGroup V] [Module ℤ_[p] V]
    (N : Subgroup G) [N.Normal]
    (layers localImage : ℕ → Subgroup G)
    (hd : Antitone layers) (hclosed : ∀ i, IsClosed (layers i : Set G))
    (hN : N = ⨅ i, layers i) (hinc : ∀ i, localImage i ≤ layers i)
    (hzero : ∀ i (x : M), (∀ g : localImage i, (g : G) • x = x) → x = 0),
    let vₚ : RationalPlace := some ⟨p,Fact.out⟩
    let L := Point (Wq.baseChange ℚ_[p])
    let placePoint : L →+ kummerLocalPoints Wq (rationalLocalClosure vₚ) := kummerPadicPoint p Wq
    letI : ∀ v, DistribMulAction (rationalLocalGroup v) (kummerLocalPoints Wq (rationalLocalClosure v)) :=
      fun v => kummerLocalAction Wq (rationalLocalAction v)
    let placeInc := fun v => kummerLocalInc Wq (pl.emb v)
    let S := kummerSelmerGroup pl.res placeInc (galoisPrimary p E).subtype
    let A := kummerShaGroup pl.res placeInc p
    ∀
    (B : Fin 2 → AddSubgroup ((N → M) ⧸ (signedCoboundary N M).range))
    (i : Fin 2) (σ : B i ≃+ B i) (towerGenerator : G)
    (hσ : ∀ (b : N → M) (hb : QuotientAddGroup.mk b ∈ B i),
      (σ ⟨QuotientAddGroup.mk b, hb⟩).val =
        QuotientAddGroup.mk (fun n : N => towerGenerator • b (signedConj N towerGenerator n)))
    (col : Fin 2 → J →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    [AddCommGroup W] [Module ℤ_[p] W] [Group Δ] [Fintype Δ]
    (act : Δ →* (W ≃ₗ[ℤ_[p]] W)) (res : V →ₗ[ℤ_[p]] W) (hinj : Function.Injective res)
    (fixed : ∀ g : Δ, ∀ x : V, act g (res x) = res x)
    (c₀ : W) (gen : V) (order : Fintype.card Δ = p - 1)
    (orbit : Submodule.span ℤ_[p] (Set.range (fun g => act g c₀)) = ⊤)
    (trace_c : ∑ g : Δ, act g c₀ = ((a : ℤ_[p]) - 2) • res gen)
    (pair : J → W →ₗ[ℤ_[p]] ℤ_[p])
    (specialize : ∀ j, PowerSeries.constantCoeff (col i j) =
      if i = 0 then -(a : ℤ_[p]) * (∑ g : Δ, pair j (act g c₀)) +
        ∑ g : Δ, pair j (act g (res gen)) else -(∑ g : Δ, pair j (act g c₀)))
    {D : Type*} [AddCommGroup D] [Fintype D]
    (inc : V →+ L) (red : L →+ D) (reductionExact : Function.Exact inc red)
    (hcard : (Fintype.card D : ℤ) = (p : ℤ) + 1 - a)
    (integral : J → L →+ ℤ_[p])
    (onFormal : ∀ j v, integral j (inc v) = pair j (res v))
    (away : (N → M) → Prop)
    (cont : Continuous (pl.res vₚ)),
    let Vp := kummerLocalPoints Wq (rationalLocalClosure vₚ)
    letI : TopologicalSpace Vp := ⊥
    letI : DiscreteTopology Vp := ⟨rfl⟩
    letI := localPointContinuous Wq vₚ
    let tower := fun n => (layers n).comap (pl.res vₚ)
    let ht : Antitone tower := fun _ _ h _ hg => hd h hg
    let hres : ∀ g : kummerInfinityGroup tower, pl.res vₚ g.val ∈ N := fun g => by
      rw [hN, Subgroup.mem_iInf]
      exact fun n => (iInf_le tower n : (⨅ j, tower j) ≤ tower n) g.property
    let fix : ∀ (x : L) (g : rationalLocalGroup vₚ), g • placePoint x = placePoint x :=
      fun x => (kummerPadicPoint_range p Wq _).mp ⟨x,rfl⟩
    let div : ∀ n : ℕ, ∀ x : L, ∃ y : Vp, p^n • y = placePoint x :=
      fun n x => kummerPadicDivision p Wq variety tp milne n (placePoint x)
    let U := kummerLayer p tower Vp
    let up := kummerLayerUp p tower Vp ht
    let locInf := kummerTowerRestriction p tower Vp ht N (pl.res vₚ) (placeInc vₚ) hres
    let resK := kummerLayerRes p tower placePoint fix div
    ∀ {V₁ : ℕ → Type*} [∀ n, AddCommGroup (V₁ n)]
    (down : ∀ n, V₁ (n+1) →+ V₁ n) (proj : ∀ n, J →+ V₁ n)
    (f : ∀ n, V₁ n →+ U n →+ ZMod (p ^ n))
    (adj : ∀ n t u, f (n+1) t (up n (n+1) (Nat.le_succ n) u) =
      ↑(p * (f n (down n t) u).val))
    (compat : ∀ n j, down n (proj (n+1) j) = proj n j)
    (hk : ∀ n j x, f n (proj n j) (resK n x) = PadicInt.toZModPow n (integral j x))
    (awayRes : ∀ c : G → M, QuotientAddGroup.mk c ∈ S → away (fun k : N => c k))
    (signed : ∀ b : N → M, Continuous b → (∀ g h, b (g * h) = b g + g • b h) → away b →
      (∀ n u, tateInc up n u = locInf b →
        ∀ j : LinearMap.ker (col i), f n (proj n j.val) u = 0) → QuotientAddGroup.mk b ∈ B i)
    [Module ℤ_[p] (KummerChar A)]
    [Module ℤ_[p] (KummerChar (Wq.Point ⊗[ℤ] ↥(kummerPrimary p)))]
    [Module ℤ_[p] (KummerChar S)]
    [Module ℤ_[p] (KummerChar (B i))]
    [∀ j, Module (PowerSeries ℤ_[p]) (KummerChar (B j))]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) (KummerChar (B i))]
    [Module.Finite (PowerSeries ℤ_[p]) (KummerChar (B i))]

    (ξ : Fin 2 → PowerSeries ℤ_[p]) (lenS : ∀ j, Module.IsTorsion (PowerSeries ℤ_[p]) (KummerChar (B j)) → HasElementaryCharacteristic (KummerChar (B j)) (ξ j)) (zeroOfNonTorsion : ∀ j, ¬ Module.IsTorsion (PowerSeries ℤ_[p]) (KummerChar (B j)) → ξ j = 0)
    (pairing : ∀ (χ : KummerChar (B i)) b,
      ((PowerSeries.X : PowerSeries ℤ_[p]) • χ) (σ b) + χ (σ b) = χ b)
    (ho : (ξ i).order = Module.finrank ℤ Wq.Point),
    (Finite A ∧ Finite (groupNatural (σ.toAddMonoidHom - AddMonoidHom.id (B i))).ker ∧
      Finite ((B i ⧸ (σ.toAddMonoidHom - AddMonoidHom.id (B i)).range) ⧸ (groupNatural (σ.toAddMonoidHom - AddMonoidHom.id (B i))).range)) ∧
    ∀ (I : Ideal (PowerSeries ℤ_[p])) [I.IsPrime], I = Ideal.span {PowerSeries.X} →
      Nonempty ((Localization I.primeCompl ⊗[PowerSeries ℤ_[p]] KummerChar (B i))
        ≃ₗ[Localization I.primeCompl] (Fin (Module.finrank ℤ Wq.Point) → Localization I.primeCompl ⧸
          Ideal.span {algebraMap (PowerSeries ℤ_[p]) (Localization I.primeCompl) PowerSeries.X})) := by
  intro E M V J W Δ _ _ _ _ N _ layers localImage hd hclosed hN hinc hzero
  intro vₚ L placePoint placeInc S A B i σ towerGenerator hσ col _ _ _ _ act res hinj fixed c₀ gen order orbit trace_c pair specialize D _ _ inc red reductionExact hcard integral onFormal away cont
  intro Vp tower ht hres fix div U up locInf resK V₁ _ down proj f adj compat hk awayRes signed _ _ _ _ _ _ _ ξ lenS zeroOfNonTorsion pairing ho
  letI : TopologicalSpace Vp := ⊥
  letI : DiscreteTopology Vp := ⟨rfl⟩
  letI : ∀ v, DistribMulAction (rationalLocalGroup v) (kummerLocalPoints Wq (rationalLocalClosure v)) :=
    fun v => kummerLocalAction Wq (rationalLocalAction v)
  letI := localPointContinuous Wq vₚ
  letI := weierstrassAction Wq Ω
  letI := galoisPrimaryAction p E G
  haveI := galoisPointContinuous Wq Ω
  haveI := galoisPrimary_continuous p (Point (Wq.baseChange Ω)) G
  refine selmer_rational_places_row hp a ha Wq variety t milne pl tp N layers localImage hd
    hclosed hN hinc hzero B i σ towerGenerator hσ col act res hinj fixed c₀ gen order orbit
    trace_c pair specialize inc red reductionExact hcard integral onFormal away up down proj f
    adj compat locInf resK hk (kummerLayerRepr p tower Vp) (kummerLayerZero p tower Vp)
    (kummerLayerRep p tower placePoint fix div) (kummerLayerStep p tower Vp ht) ?_
    awayRes signed ξ lenS zeroOfNonTorsion pairing ho
  intro c hc n kill
  have equiv := fun v => kummerLocalEquivariant Wq (pl.res v) (rationalLocalAction v)
    (pl.emb v) (pl.comm v)
  have hS := kummerSelmerGroup_iff pl.res placeInc _ equiv
    (galoisPrimary_equivariant p (Point (Wq.baseChange Ω)) G)
  obtain ⟨y,hy⟩ := ((hS c).mp hc).2.2 vₚ
  have closedTower (j : ℕ) : IsClosed (tower j : Set (rationalLocalGroup vₚ)) :=
    (hclosed j).preimage cont
  exact kummerTowerRestriction_on_division p tower Vp ht closedTower N (pl.res vₚ)
    (placeInc vₚ) hres c y hy n kill

end Q484.Signed