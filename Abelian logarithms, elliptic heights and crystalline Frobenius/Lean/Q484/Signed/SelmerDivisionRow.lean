import Q484.Signed.KummerLocalRestriction
import Q484.Signed.KummerLocalDivision
import Q484.Signed.KummerCanonicalPlaces
import Q484.Signed.SelmerActualTate
namespace Q484.Signed
open Q484.Height Q484.Geometry WeierstrassCurve.Affine
open scoped TensorProduct
local notation "Ω" => AlgebraicClosure ℚ
local notation "G" => (Ω ≃ₐ[ℚ] Ω)
local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

set_option maxHeartbeats 8000000 in
theorem selmer_division_signed_row {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : ℤ) (ha : (p : ℤ) ∣ a)
    [DecidableEq Ω] (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
    [TopologicalSpace (Point (Wq.baseChange Ω))] [DiscreteTopology (Point (Wq.baseChange Ω))]
    (variety : AbelianVariety ℚ) (t : geometricPointComparison variety Wq)
    (milne : variety.MilneFiniteFlat) :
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
    (hzero : ∀ i (x : M), (∀ g : localImage i, (g : G) • x = x) → x = 0)
    {Places : Type*} {placeGroup : Places → Type*} [∀ v, Group (placeGroup v)]
    {fields : Places → Type*} [∀ v, Field (fields v)] [∀ v, Algebra ℚ (fields v)]
    [∀ v, DecidableEq (fields v)]
    (placeRes : ∀ v, placeGroup v →* G)
    (placeAct : ∀ v, placeGroup v →* (fields v ≃ₐ[ℚ] fields v))
    (emb : ∀ v, Ω →ₐ[ℚ] fields v)
    (comm : ∀ v g x, emb v (placeRes v g x) = placeAct v g (emb v x)),
    letI : ∀ v, DistribMulAction (placeGroup v) (kummerLocalPoints Wq (fields v)) :=
      fun v => kummerLocalAction Wq (placeAct v)
    let placeInc := fun v => kummerLocalInc Wq (emb v)
    let S := kummerSelmerGroup placeRes placeInc (galoisPrimary p E).subtype
    let A := kummerShaGroup placeRes placeInc p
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
    {L D : Type*} [AddCommGroup L] [AddCommGroup D] [Fintype D]
    (inc : V →+ L) (red : L →+ D) (reductionExact : Function.Exact inc red)
    (hcard : (Fintype.card D : ℤ) = (p : ℤ) + 1 - a)
    (integral : J → L →+ ℤ_[p])
    (onFormal : ∀ j v, integral j (inc v) = pair j (res v))
    (away : (N → M) → Prop)
    (vₚ : Places)
    (placePoint : L →+ kummerLocalPoints Wq (fields vₚ))
    (pointInj : Function.Injective placePoint)
    (pointFixed : ∀ x : kummerLocalPoints Wq (fields vₚ),
      x ∈ placePoint.range ↔ ∀ g : placeGroup vₚ, g • x = x)
    (pointDiv : ∀ (n : ℕ) x, ∃ y, p ^ n • y = placePoint x),
    letI := galoisPrimaryAction p (kummerLocalPoints Wq (fields vₚ)) (placeGroup vₚ)
    let T := ↥(galoisPrimary p (kummerLocalPoints Wq (fields vₚ)))
    let H := (placeGroup vₚ → T) ⧸ (signedCoboundary (placeGroup vₚ) T).range
    let loc := fun c : G → M =>
      (QuotientAddGroup.mk' (signedCoboundary (placeGroup vₚ) T).range)
        (fun d => primaryPlaceMap p (placeInc vₚ) (c (placeRes vₚ d)))
    ∀
    {U V₁ : ℕ → Type*} [∀ n, AddCommGroup (U n)] [∀ n, AddCommGroup (V₁ n)]
    (up : ∀ n m, n ≤ m → U n →+ U m) [DirectedSystem U (up · · ·)]
    (down : ∀ n, V₁ (n+1) →+ V₁ n) (proj : ∀ n, J →+ V₁ n)
    (f : ∀ n, V₁ n →+ U n →+ ZMod (p ^ n))
    (adj : ∀ n t u, f (n+1) t (up n (n+1) (Nat.le_succ n) u) =
      ↑(p * (f n (down n t) u).val))
    (compat : ∀ n j, down n (proj (n+1) j) = proj n j)
    (locInf : (N → M) → DirectLimit U up)
    (locRes : H →+ DirectLimit U up)
    (resK : ∀ n, L →+ U n)
    (hr : ∀ c : G → M, QuotientAddGroup.mk c ∈ S →
      locInf (fun k : N => c k) = locRes (loc c))
    (hres : ∀ n x (y : kummerLocalPoints Wq (fields vₚ)) (c : placeGroup vₚ → T),
      p ^ (n : ℕ) • y = placePoint x → (∀ g : placeGroup vₚ, (c g).val = g • y - y) →
      locRes (QuotientAddGroup.mk c) = tateInc up n (resK n x))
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
  intro E M
  letI := weierstrassAction Wq Ω
  letI := galoisPrimaryAction p (Point (Wq.baseChange Ω)) G
  haveI := galoisPointContinuous Wq Ω
  haveI := galoisPrimary_continuous p (Point (Wq.baseChange Ω)) G
  intro V J W Δ _ _ _ _ N _ layers localImage hd hclosed hN hinc hzero Places placeGroup _ fields _ _ _ placeRes placeAct emb comm placeInc S A B i σ towerGenerator hσ col _ _ _ _ act res hinj fixed c₀ gen order orbit trace_c pair specialize L D _ _ _ inc red reductionExact hcard integral onFormal away vₚ placePoint pointInj pointFixed pointDiv T H loc U V₁ _ _ up _ down proj f adj compat locInf locRes resK hr hres hk awayRes signed _ _ _ _ _ _ _ ξ lenS zeroOfNonTorsion pairing ho
  letI : ∀ v, DistribMulAction (placeGroup v) (kummerLocalPoints Wq (fields v)) :=
    fun v => kummerLocalAction Wq (placeAct v)
  have equiv := fun v => kummerLocalEquivariant Wq (placeRes v) (placeAct v) (emb v) (comm v)
  have hS := kummerSelmerGroup_iff placeRes placeInc _ equiv
    (galoisPrimary_equivariant p (Point (Wq.baseChange Ω)) G)
  have hA := kummerShaGroup_iff placeRes placeInc equiv p
  letI := galoisPrimaryAction p (kummerLocalPoints Wq (fields vₚ)) (placeGroup vₚ)
  obtain ⟨kummer,localFormula,witness⟩ := local_restricted_classes p (placeRes vₚ)
    (placeInc vₚ) placePoint pointInj pointFixed pointDiv
  have hfrac (x : L) (n : ℕ) :
      locRes (kummer (x ⊗ₜ[ℤ] kummerFraction p n)) = tateInc up n (resK n x) := by
    obtain ⟨y,c,hy,hc,he⟩ := witness x n
    rw [← he]
    exact hres n x y c hy hc
  have localCond (c : G → M) (hc : QuotientAddGroup.mk c ∈ S) : loc c ∈ kummer.range := by
    obtain ⟨cont,_,triv⟩ := (hS c).mp hc
    exact kummer_local_condition p placeRes placeInc (galoisPrimary p E).subtype
      (fun x => by obtain ⟨k,hk⟩ := x.property; exact ⟨k,Subtype.ext hk⟩) vₚ placePoint (fun x => (pointFixed x).mpr) loc kummer localFormula c cont triv
  have hn : ξ i ≠ 0 := by
    intro h
    rw [h] at ho
    simp at ho
  have present := lenS i (by
    by_contra h
    exact hn (zeroOfNonTorsion i h))
  exact selmer_actual_direct_tate hp a ha Wq variety t milne N layers localImage hd hclosed hN hinc
    hzero S (B i) σ towerGenerator hσ (col i) (decide (i = 0)) act res hinj fixed c₀ gen order orbit
    trace_c pair (by simpa using specialize) inc red reductionExact hcard integral onFormal away
    up down proj f adj compat loc locInf kummer locRes resK hr hfrac hk localCond awayRes signed
    A placeRes placeInc equiv hS hA present pairing ho

end Q484.Signed

