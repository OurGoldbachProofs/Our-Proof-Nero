import Q484.Height.GeometricPoincare
import Q484.HeightGrid.UpperGalois
open CategoryTheory.Limits
open Filter Q484.Criterion
open scoped Classical
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction weierstrassKernelUnits cartierFact
variable {I K L : Type} [LinearOrder I] [Fintype I]
  [Field K] [NumberField K] [DecidableEq K] [Field L] [CharZero L] [Algebra K L] 
   [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  (W : WeierstrassCurve.Affine K) [W.IsElliptic]
  (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
  (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
  (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
  (ha : ∀ m : ℕ, m ≠ 0 → Nat.card (killedBy m (Point (W.baseChange L))) = m ^ 2)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

local notation "El" => Point (W.baseChange L)
local notation "BaseCoord" => algebraicBettiBasis W L exp Λ hexp hinj exactness
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem poincare_stage
    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ El)
    (hb : ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) y, identify (g • y) = g • identify y)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (n : ℤ) (nonzero : n ≠ 0)
    (E : Matrix (Fin 2) (Fin 2) ℤ)
    (skew : ∀ i j, E i j = -E j i) (unit : IsUnit E.det)
    (P : I → W.Point) (tower : Nat.Primes → ℕ → I → El)
    (start : ∀ l j, l.val • tower l 0 j = weierstrassBasePoint W L (P j))
    (step : ∀ l k j, l.val • tower l (k+1) j = tower l k j)
    (incMap : ∀ j, Additive Lˣ →+ schemePoints (S j) (Over.mk (fieldSpecMap K L)))
    (surj :  ∀ j, Function.Surjective (identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))))
    (inj : ∀ j, Function.Injective (incMap j))
    (hex : ∀ j y, identify (mapFieldPoints (L := L) (f j) y) = 0 ↔ ∃ z, incMap j z = y)
    (inc : ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) j z, incMap j (g • z) = g • incMap j z)
    (proj : ((fun k => identify (mapFieldPoints (arrow ≫ Pi.π (fun _ : I => B) k)
      (restrictPoints G (fieldPointArrow K L) R)))) =
      fun j => weierstrassBasePoint W L (P j))
    (ho : letI : TopologicalSpace El := ⊥
          IsOpen ((adelicKummerMap W L P tower start step).range : Set (adelicTate I El)))
    (div : ∀ m : ℕ, 0 < m → Function.Surjective (fun a : El => m • a))
    (frames : ∀ᶠ l : Nat.Primes in Filter.cofinite,
    let π := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
    ∃
    (e : killedBy l.val El →+ (killedBy l.val El →+ killedBy l.val (Additive Lˣ)))
    (alt : ∀ v, e v v = 0)
    (comparison : ∀ (x y : killedBy l.val El),
      x.val = (periodTower W L exp Λ hexp hinj exactness ha).val l 0 0 →
      y.val = (periodTower W L exp Λ hexp hinj exactness ha).val l 0 1 →
      algebraMap L ℂ ((e x y).val.toMul : L) =
        Complex.exp (2 * Real.pi * Complex.I * ((-E 0 1 : ℤ) : ℂ) / l.val))
    (weil : ∀ (g : (weierstrassKernel W L l.val)) v w, torsionTranslate l.val g (e v w) =
      e (torsionTranslate l.val g v) (torsionTranslate l.val g w)),
    Nonempty (∀ j : PairIndex I, RigidFrame l.val (weierstrassBasePoint W L (P j.val.2))
      ⟨tower l 0 j.val.2, start l j.val.2⟩
      (weierstrassKernel_base W L l.val (P j.val.2)) (incMap j) (π j) e))
    (r₀ : ℕ) (w : Col I (PairIndex I) → ℂ) (H : ℕ → ℕ → ℤ) (ε : ℕ → ℕ → ℝ)
    (j l : ℕ → ℕ) (pool : ℕ → Finset ℕ) [∀ t, ∀ p : ↥(pool t), Fact p.val.Prime]
    (hH : ∀ᶠ t in atTop, ∀ i < j t, H t i ≤ (2:ℤ)^(l t))
    (hp : ∀ᶠ t in atTop, (pool t).Nonempty)
    (many : ∀ q : ℕ, ∀ᶠ t in atTop,
      2*(q + l t * (Fintype.card (MarkWord I (PairIndex I) (2*r₀))+1)) ≤ (pool t).card)

    {M : ℕ → Type} [∀ t, Field (M t)] [∀ t, NumberField (M t)]
    [∀ t, Algebra K (M t)] [∀ t, IsScalarTower ℚ K (M t)]
    [∀ t, FiniteDimensional K (M t)] [∀ t, IsGalois K (M t)]
    [∀ t, Algebra (M t) L] [∀ t, IsScalarTower K (M t) L]
    [∀ t, Fintype (M t ≃ₐ[K] M t)]
    {N q : ℕ → ℕ} [∀ t, NeZero (N t)]
    (hq : ∀ t, q t ∣ N t) (hd : ∀ t, ∀ p : ↥(pool t), p.val ∣ N t)
    (base : MarkWord I (PairIndex I) (2*r₀))

    (Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
    (hQ : ∀ t, N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R)
    (onto : ∀ t, Function.Surjective (torsionProjection (N t) (towerPoints K (M t) L G)))
    (onto₀ : ∀ t, Function.Surjective (torsionProjection (N t) (towerPoints K (M t) L B)))
    (y : ℕ → ℕ) (hy : Tendsto y atTop atTop)
    (r u : ℕ → ℕ) (b x D : ℕ → ℝ) (c a : ℝ)
    (hc : 0 < c) (haPos : 0 < a) (hD : Tendsto D atTop atTop)
    (bounds : ∀ᶠ t in atTop, 0 < r t ∧ 0 < y t ∧ ∀ p ∈ pool t, y t ≤ p)
    (budget : ∀ᶠ t in atTop, 8 * (r t * u t) ≤ (pool t).card ∧
      (∀ p ∈ pool t, b t ≤ 1 / (p:ℝ)) ∧ 0 ≤ x t ∧ x t ≤ 1 ∧
      x t ≤ u t * b t ∧ c * D t ^ (-a / 2) ≤ (x t / 2) ^ (r t)) :
    ((-E 0 1 = 1 ∨ -E 0 1 = -1) ∧
    ∃ (β : ∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
      (basis : ∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t)),
    let σ := fun t => wordRepresentation (2*r₀)
      (columnProduct (columnLinear (N t) (restrictPoints G (fieldPointArrow K (M t)) R)
        (Q t) (hQ t) (fun g : M t ≃ₐ[K] M t => smul_extendPoints g R) (basis t))
        (pureRepresentation (N t) (β t)))
    let F := fun t => stageForms (symmetryForms (Col I (PairIndex I)) (2*r₀)) (pureCoordinates (2*r₀) w)
      (H t) (ε t) (j t)
    let W := fun t (p : ↥(pool t)) => reducedEquationLattice p.val (F t)
    ∀ (B : ∀ t, ∀ p : ↥(pool t), Submodule (ZMod p.val) (MarkWord I (PairIndex I) (2*r₀) → ZMod p.val))
      [∀ t, ∀ p : ↥(pool t), Fintype (B t p →ₗ[ZMod p.val] W t p)]
      (h : ∀ t, ∀ p : ↥(pool t), IsCompl (W t p) (B t p)),
      (∀ᶠ t in atTop, ∀ z : ∀ p : ↥(pool t), B t p →ₗ[ZMod p.val] W t p,
        Nonempty (NodeOrbitData base (pool t) (hq t) (hd t) (F t) (B t) (h t)
          (σ t) (r t) (y t) z (D t ^ (-a)))) →
      ∀ᶠ t in atTop, ∀ u₀ c₀, ∀ v ∈ markedStage r₀ w (H t) (ε t) (j t),
        tensorAction (2*r₀) (markMatrix (fun j : PairIndex I => j.val.1) (fun j => j.val.2) ((-E 0 1 : ℤ):ℂ) (n:ℂ) u₀ c₀) v ∈
          markedStage r₀ w (H t) (ε t) (j t)) := by
  obtain ⟨sign, image⟩ := geometric_poincare_image W G exp Λ hexp hinj exactness ha
    f arrow v sq identify hb R n nonzero E skew unit P tower start step incMap surj inj hex inc proj ho
  let π := fun j => identify.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
  let φ := (schemeFibreEquiv (L := L) f arrow v sq).trans
      (fibreChange identify (fun j => mapFieldPoints (L := L) (f j)))
  let i := realizedInjection π incMap hex φ
  let p := realizedProjection π φ
  have hi : Function.Injective i := φ.symm.injective.comp (fibreInjection_injective π incMap hex inj)
  have hp' : Function.Surjective p := (fibreProjection_surjective π surj).comp φ.surjective
  have he : ∀ y, p y = 0 ↔ ∃ z, i z = y := by
    intro t
    change fibreProjection π (φ t) = 0 ↔ ∃ z, φ.symm (fibreInjection π incMap hex z) = t
    rw [fibre_exact π incMap hex]
    apply exists_congr
    intro z
    constructor
    · intro h
      rw [h, φ.symm_apply_apply]
    · intro h
      exact (φ.apply_symm_apply _).symm.trans (congrArg φ h)
  refine ⟨sign, markedStage_stable_of_galois W exp Λ hexp hinj exactness ha G B
    (-E 0 1) n nonzero R i p hi hp' he div identify hb r₀ w H ε j l pool hH hp many
    hq hd base Q hQ onto onto₀ ?_ y hy r u b x D c a hc haPos hD bounds budget⟩
  filter_upwards [image, frames] with prime hprime frame
  obtain ⟨e,alt,comparison,weil,⟨D'⟩⟩ := frame
  obtain ⟨q,d,hs,fixed,_,_,ab,tor,full⟩ :=
    hprime e alt comparison weil D' (div _ prime.property.pos)
  exact ⟨q,d,hs,fixed,ab,tor,full⟩

end Q484.Height
