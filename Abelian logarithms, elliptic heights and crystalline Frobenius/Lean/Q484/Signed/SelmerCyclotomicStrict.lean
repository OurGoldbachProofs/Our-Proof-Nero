import Q484.Signed.SelmerStrictFinite
import Q484.Signed.SelmerFiniteSigns
import Q484.Signed.CyclotomicTateNatural
import Q484.Signed.CyclotomicCovariance
import Q484.Signed.CyclotomicSigned
import Q484.Signed.KummerAllAway
import Q484.Signed.CyclotomicLocal
import Q484.Signed.CyclotomicLayer
import Q484.Signed.SelmerRationalBasePair
import Q484.Signed.KummerLayerBase
import Q484.Signed.SelmerBasePair
import Q484.Signed.SelmerRationalSigned
import Q484.Signed.KummerRationalHZero
import Q484.Signed.SelmerRationalTower
import Q484.Signed.KummerRationalAway
import Q484.Signed.KummerEmbeddingsCont
import Q484.Signed.KummerTowerAdd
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

set_option maxHeartbeats 22000000 in
theorem selmer_cyclotomic_strict {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : ℤ) (ha : (p : ℤ) ∣ a)
    [DecidableEq Ω] (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
    [TopologicalSpace (Point (Wq.baseChange Ω))] [DiscreteTopology (Point (Wq.baseChange Ω))]
    (variety : AbelianVariety ℚ) (t : geometricPointComparison variety Wq)
    (milne : variety.MilneFiniteFlat) (pl : RationalLocalData)
    (tp : variety.pointsOver (AlgebraicClosure ℚ_[p]) ≃+ Point (Wq.baseChange (AlgebraicClosure ℚ_[p]))) :
    let E := Point (Wq.baseChange Ω)
    let M := ↥(galoisPrimary p E)
    letI := weierstrassAction Wq Ω
    letI := galoisPrimaryAction p E G
    letI := galoisPointContinuous Wq Ω
    letI := galoisPrimary_continuous p (Point (Wq.baseChange Ω)) G
    ∀
    {V J W Δ : Type*}
    
     [AddCommGroup J] [Module (PowerSeries ℤ_[p]) J] [AddCommGroup V] [Module ℤ_[p] V],
    let layers := cyclotomicLayer p
    let N := ⨅ i, layers i
    letI : N.Normal := cyclotomicInfinity_normal p
    let hd : Antitone layers := cyclotomicLayer_antitone p
    let hclosed : ∀ i, IsClosed (layers i : Set G) := cyclotomicLayer_closed p
    let hN : N = ⨅ i, layers i := rfl
    let vₚ : RationalPlace := some ⟨p,Fact.out⟩
    letI := kummerLocalAction Wq (rationalLocalAction vₚ)
    (∀ (i : ℕ) (y : kummerLocalPoints Wq (rationalLocalClosure vₚ)),
      (∀ g : rationalLocalGroup vₚ, (∀ z : rationalLocalClosure vₚ, z^(p^(i+1)) = 1 → g z = z) → g • y = y) → p • y = 0 → y = 0) →
    let L := Point (Wq.baseChange ℚ_[p])
    let placePoint : L →+ kummerLocalPoints Wq (rationalLocalClosure vₚ) := kummerPadicPoint p Wq
    letI : ∀ v, DistribMulAction (rationalLocalGroup v) (kummerLocalPoints Wq (rationalLocalClosure v)) :=
      fun v => kummerLocalAction Wq (rationalLocalAction v)
    let placeInc := fun v => kummerLocalInc Wq (pl.emb v)
    let S := kummerSelmerGroup pl.res placeInc (galoisPrimary p E).subtype
    let A := kummerShaGroup pl.res placeInc p
    ∀
    (i : Fin 2)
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
    (onFormal : ∀ j v, integral j (inc v) = pair j (res v)),
    let away := cyclotomicAway N (selmerAwayGroup N vₚ pl.res (fun v => (placeInc v).comp (galoisPrimary p E).subtype))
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
    let V₀ := kummerLayer p (fun _ => (⊤ : Subgroup (rationalLocalGroup vₚ))) Vp
    ∀
    (down : ∀ n, U (n+1) →+ U n) (proj : ∀ n, J →+ U n)
    (f : ∀ n, U n →+ U n →+ ZMod (p ^ n))
    (adj : ∀ n t u, f (n+1) t (up n (n+1) (Nat.le_succ n) u) =
      ↑(p * (f n (down n t) u).val))
    (compat : ∀ n j, down n (proj (n+1) j) = proj n j)

    (cor : ∀ n, U n →+ V₀ n) (base : ∀ n, J →+ V₀ n)
    (basePair : ∀ n, V₀ n →+ kummerLayer p (fun _ => (⊤ : Subgroup (rationalLocalGroup vₚ))) Vp n →+ ZMod (p ^ n))
    (adjBase : ∀ n v u, f n v (kummerLayerBaseRestriction p tower Vp n u) =
      basePair n (cor n v) u)
    (compatBase : ∀ n j, cor n (proj n j) = base n j)
    (kummerBase : ∀ n j x, basePair n (base n j)
      (kummerLayerRes p (fun _ => (⊤ : Subgroup (rationalLocalGroup vₚ))) placePoint fix div n x) =
      PadicInt.toZModPow n (integral j x)),
    let tate := (selmerSignedPairing p up down proj f adj compat).choose
    let closedTower : ∀ j, IsClosed (tower j : Set (rationalLocalGroup vₚ)) :=
      fun j => (hclosed j).preimage (pl.continuous_res vₚ)
    let hloc := kummerTowerRestriction_add_zero p tower Vp ht closedTower N (pl.res vₚ)
      (placeInc vₚ) hres (pl.continuous_res vₚ)
      (kummerLocalEquivariant Wq (pl.res vₚ) (rationalLocalAction vₚ) (pl.emb vₚ) (pl.comm vₚ))
    let B := fun j : Fin 2 => selmerSignedGroup away locInf tate (col j) hloc.1
    letI : ∀ n, (tower n).Normal := fun n => by
      change ((cyclotomicLayer p n).comap (pl.res vₚ)).Normal
      infer_instance
    ∀ (gammaLocal : rationalLocalGroup vₚ) (u : (PowerSeries ℤ_[p])ˣ)
    (invariant : ∀ n v w, f n (cyclotomicLayerConj p tower Vp gammaLocal n v)
      (cyclotomicLayerConj p tower Vp gammaLocal n w) = f n v w)
    (equiv : ∀ n j, proj n (u.val • j) = (cyclotomicLayerConj p tower Vp gammaLocal n).symm (proj n j)),
    let finiteCov := cyclotomic_tate_natural p tower Vp proj f gammaLocal u.val invariant equiv
    let towerGenerator := pl.res vₚ gammaLocal
    let cov := cyclotomic_covariance p tower Vp ht closedTower N (pl.res vₚ) (placeInc vₚ)
      hres (pl.continuous_res vₚ)
      (kummerLocalEquivariant Wq (pl.res vₚ) (rationalLocalAction vₚ) (pl.emb vₚ) (pl.comm vₚ))
      down proj f adj compat gammaLocal u.val finiteCov
    let σ := cyclotomicStableEquiv (cyclotomicConj N M towerGenerator) (B i)
      (cyclotomic_signed_stable N _ locInf tate (col i) hloc.1 towerGenerator u cov)
    ∀
    [Module ℤ_[p] (KummerChar A)]
    [Module ℤ_[p] (KummerChar (Wq.Point ⊗[ℤ] ↥(kummerPrimary p)))]
    [Module ℤ_[p] (KummerChar S)]
    [Module ℤ_[p] (KummerChar (B i))]
    [∀ j, Module (PowerSeries ℤ_[p]) (KummerChar (B j))]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) (KummerChar (B i))]
    [Module (PowerSeries ℤ_[p]) (KummerChar (selmerStrictGroup away locInf hloc.1))]
    (perfect : Function.Surjective tate) (surj : ∀ j, Function.Surjective (col j))
    (hsmul : ∀ j (r : PowerSeries ℤ_[p]) (χ : KummerChar (B j))
      (x : selmerStrictGroup away locInf hloc.1),
      let inc := selmerStrictInclusion away locInf hloc.1 tate (col j)
      (r • χ) (inc x) = (r • kummerPull inc χ) x)
    (lin : ∀ j (r : PowerSeries ℤ_[p]) (z : J),
      let loc := selmerStrictLoc away locInf hloc.1 tate (col j) hloc.2
      kummerPull loc (tate (r • z)) = r • kummerPull loc (tate z))
    {Coeff : Type*} [Field Coeff] (analytic : Fin 2 → PowerSeries Coeff)
    (someNonzero : ∃ j, analytic j ≠ 0)
    (sprung : ∀ j, analytic j ≠ 0 → Module.Finite (PowerSeries ℤ_[p]) (KummerChar (B j)))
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
  intro E M V J W Δ _ _ _ _ layers N hd hclosed hN vₚ localZero
  letI : N.Normal := cyclotomicInfinity_normal p
  let localImage := kummerRationalLocalImage p pl layers
  have hinc := kummerRationalLocalImage_le p pl layers
  have hzero := kummerRationalHZero p Wq pl layers (fun i y hy => localZero i y
    (fun g hg => hy ⟨g,cyclotomic_local_mem p pl vₚ i g hg⟩))
  intro L placePoint placeInc S A i col _ _ _ _ act res hinj fixed c₀ gen order orbit trace_c pair specialize D _ _ inc red reductionExact hcard integral onFormal away
  intro Vp tower ht hres fix div U up locInf resK V₀ down proj f adj compat cor base basePair adjBase compatBase kummerBase tate closedTower hloc B gammaLocal u invariant equiv finiteCov towerGenerator cov σ _ _ _ _ _ _ _ perfect surj hsmul lin Coeff _ analytic someNonzero sprung ξ lenS zeroOfNonTorsion pairing ho
  letI : TopologicalSpace Vp := ⊥
  letI : DiscreteTopology Vp := ⟨rfl⟩
  letI : ∀ v, DistribMulAction (rationalLocalGroup v) (kummerLocalPoints Wq (rationalLocalClosure v)) :=
    fun v => kummerLocalAction Wq (rationalLocalAction v)
  letI := localPointContinuous Wq vₚ
  letI := weierstrassAction Wq Ω
  letI := galoisPrimaryAction p E G
  haveI := galoisPointContinuous Wq Ω
  haveI := galoisPrimary_continuous p (Point (Wq.baseChange Ω)) G
  haveI : Module.Finite (PowerSeries ℤ_[p]) (KummerChar (B i)) := 
    selmer_strict_finite away locInf hloc.1 tate col hloc.2 perfect surj hsmul lin analytic someNonzero sprung i
  have hk := selmer_base_pair p proj f resK integral (kummerLayerBaseRestriction p tower Vp)
    (kummerLayerRes p (fun _ => (⊤ : Subgroup (rationalLocalGroup vₚ))) placePoint fix div)
    cor base basePair (fun n x => (kummerLayerBase_res p tower placePoint fix div n x).symm)
    adjBase compatBase kummerBase
  have ha' := kummerAllAway p Wq pl N vₚ
  refine selmer_rational_tower_row hp a ha Wq variety t milne pl tp N layers localImage hd
    hclosed hN hinc hzero B i σ towerGenerator (fun _ _ => rfl) col act res hinj fixed c₀ gen order orbit
    trace_c pair specialize inc red reductionExact hcard integral onFormal (fun b => b ∈ away)
    (pl.continuous_res vₚ) down proj f adj compat hk ha'.2 ?_ ξ lenS zeroOfNonTorsion pairing ho
  intro b hb he hw hh
  exact (selmerSignedGroup_layers away (col i) up proj f locInf hloc.1 tate
    (selmerSignedPairing p up down proj f adj compat).choose_spec ha'.1 hloc.2 b).mpr
    ⟨hb,he,hw,hh⟩

end Q484.Signed



