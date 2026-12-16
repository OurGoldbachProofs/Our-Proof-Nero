import Q484.Signed.SelmerFiniteRestriction
import Q484.Signed.KummerFiniteLayers
import Q484.Signed.KummerCompatible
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
theorem selmer_layer_restriction_row {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : ℤ) (ha : (p : ℤ) ∣ a)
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
    {U V₁ : ℕ → Type*} [∀ n, AddCommGroup (U n)] [∀ n, AddCommGroup (V₁ n)]
    (up : ∀ n m, n ≤ m → U n →+ U m) [DirectedSystem U (up · · ·)]
    (down : ∀ n, V₁ (n+1) →+ V₁ n) (proj : ∀ n, J →+ V₁ n)
    (f : ∀ n, V₁ n →+ U n →+ ZMod (p ^ n))
    (adj : ∀ n t u, f (n+1) t (up n (n+1) (Nat.le_succ n) u) =
      ↑(p * (f n (down n t) u).val))
    (compat : ∀ n j, down n (proj (n+1) j) = proj n j)
    (locInf : (N → M) → DirectLimit U up)
    (resK : ∀ n, L →+ U n)
    (hk : ∀ n j x, f n (proj n j) (resK n x) = PadicInt.toZModPow n (integral j x))
    (vₚ : Places)
    (placePoint : L →+ kummerLocalPoints Wq (fields vₚ))
    (localFixed : ∀ x : kummerLocalPoints Wq (fields vₚ),
      (∀ g : placeGroup vₚ, g • x = x) → x ∈ placePoint.range)
    (isFixed : ∀ (x : L) (g : placeGroup vₚ), g • placePoint x = placePoint x)
    (divideLocal : ∀ n : ℕ, ∀ x : L, ∃ y : kummerLocalPoints Wq (fields vₚ), p ^ n • y = placePoint x)
    (repr : ∀ n, (placeGroup vₚ → kummerLocalPoints Wq (fields vₚ)) → U n)
    (zeroRepr : repr 0 0 = 0)
    (rep : ∀ (n : ℕ) (x : L) (y : kummerLocalPoints Wq (fields vₚ)), p ^ n • y = placePoint x →
      resK n x = repr n (fun g => g • y - y))
    (step : ∀ (n : ℕ) (c : placeGroup vₚ → kummerLocalPoints Wq (fields vₚ)),
      (∀ g, p ^ (n+1) • c g = 0) →
      (∀ g h, c (g*h) = c g + g • c h) →
      (∃ y : kummerLocalPoints Wq (fields vₚ), ∀ g, c g = g • y - y) →
      p • repr (n+1) c = up n (n+1) (Nat.le_succ n) (repr n (fun g => p • c g)))
    (restrict : ∀ (c : G → M), QuotientAddGroup.mk c ∈ S → ∀ n : ℕ,
      (∀ g : placeGroup vₚ, p^n • placeInc vₚ (c (placeRes vₚ g)).val = 0) →
      locInf (fun k : N => c k) = tateInc up n
        (repr n (fun g => placeInc vₚ (c (placeRes vₚ g)).val)))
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
  intro V J W Δ _ _ _ _ N _ layers localImage hd hclosed hN hinc hzero Places placeGroup _ fields _ _ _ placeRes placeAct emb comm placeInc S A B i σ towerGenerator hσ col _ _ _ _ act res hinj fixed c₀ gen order orbit trace_c pair specialize L D _ _ _ inc red reductionExact hcard integral onFormal away U V₁ _ _ up _ down proj f adj compat locInf resK hk vₚ placePoint localFixed isFixed divideLocal repr zeroRepr rep step restrict awayRes signed _ _ _ _ _ _ _ ξ lenS zeroOfNonTorsion pairing ho
  letI : ∀ v, DistribMulAction (placeGroup v) (kummerLocalPoints Wq (fields v)) :=
    fun v => kummerLocalAction Wq (placeAct v)
  obtain ⟨resZero,resSucc⟩ := kummer_layer_transition up p placePoint isFixed divideLocal resK
    repr zeroRepr rep step
  refine selmer_finite_restriction_row hp a ha Wq variety t milne N layers localImage hd
    hclosed hN hinc hzero placeRes placeAct emb comm B i σ towerGenerator hσ col act res
    hinj fixed c₀ gen order orbit trace_c pair specialize inc red reductionExact hcard integral
    onFormal away up down proj f adj compat locInf resK resZero resSucc hk vₚ placePoint
    localFixed ?_ awayRes signed ξ lenS zeroOfNonTorsion pairing ho
  intro c hc n x y hy hcoc
  have ht (g : placeGroup vₚ) : p^n • placeInc vₚ (c (placeRes vₚ g)).val = 0 := by
    rw [hcoc,smul_sub,smul_comm (p^n) g,hy,isFixed,sub_self]
  exact (restrict c hc n ht).trans (congrArg (tateInc up n)
    ((congrArg (repr n) (funext hcoc)).trans (rep n x y hy).symm))

end Q484.Signed