import Q484.HeightGrid.UpperGalois
import Q484.Height.ColumnField
import Q484.Upper.Tower
import Q484.Height.ColumnPool
open Filter Q484.Criterion
open scoped Classical
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction

variable {I K L : Type} [LinearOrder I] [Fintype I]
  [Field K] [NumberField K] [Field L] [Algebra K L] 
   [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  (W : WeierstrassCurve.Affine K)
  (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
  (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
  (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
  (ha : ∀ m : ℕ, m ≠ 0 → Nat.card (killedBy m (Point (W.baseChange L))) = m ^ 2)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

local notation "El" => Point (W.baseChange L)
local notation "BaseCoord" => algebraicBettiBasis W L exp Λ hexp hinj exactness
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))

local instance orbitPoolFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem markedStage_stable_of_field (e n : ℤ) (hn : n ≠ 0)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (i : (PairIndex I → Additive Lˣ) →+ ExtPts) (π : ExtPts →+ (I → El))
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hex : ∀ y, π y = 0 ↔ ∃ z, i z = y)
    (div : ∀ m : ℕ, 0 < m → Function.Surjective (fun a : El => m • a))
    (b₀ : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ El)
    (hb₀ : ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) y, b₀ (g • y) = g • b₀ y)
    (r₀ : ℕ) (w : Col I (PairIndex I) → ℂ) (H : ℕ → ℕ → ℤ) (ε : ℕ → ℕ → ℝ)
    (j l : ℕ → ℕ) (pool : ℕ → Finset ℕ) [∀ t, ∀ p : ↥(pool t), Fact p.val.Prime]
    (hH : ∀ᶠ t in atTop, ∀ i < j t, H t i ≤ (2:ℤ)^(l t))
    (hp : ∀ᶠ t in atTop, (pool t).Nonempty)
    (many : ∀ q : ℕ, ∀ᶠ t in atTop,
      2*(q + l t * (Fintype.card (MarkWord I (PairIndex I) (2*r₀))+1)) ≤ (pool t).card)

    [Algebra.IsAlgebraic K L] [CharZero L]
    [LocallyOfFiniteType G.hom] [LocallyOfFiniteType B.hom]
    (ground : ℕ → IntermediateField K L) [∀ t, FiniteDimensional K (ground t)]
    {N q : ℕ → ℕ} [∀ t, NeZero (N t)]
    (hq : ∀ t, q t ∣ N t) (hd : ∀ t, ∀ p : ↥(pool t), p.val ∣ N t)
    (base : MarkWord I (PairIndex I) (2*r₀))

    (image : ∀ᶠ l : Nat.Primes in cofinite,
      let r := restrictPoints G (fieldPointArrow K L) R
      ∃ (q : ExtPts) (d : killedBy l.val ExtPts ≃+ TorsionCoords I l.val)
        (hs : l.val • (n • q) = n • r)
        (base : ∀ g : weierstrassKernel W L l.val, g • (n • r) = n • r),
      (∀ z, (d z).1 = coordinateKilledBy l.val I (BaseCoord l.val l.property.ne_zero (ha _ l.property.ne_zero))
        (torsionProjection l.val π z)) ∧
      (∀ w, d (torsionProjection l.val i w) = (0,coordinateKilledBy l.val (PairIndex I)
        (bettiRoot l.val (canonicalRoot L l.val l.property.ne_zero)
          (canonicalRoot_primitive L l.val l.property.ne_zero)) w)) ∧
      ∀ u c, ∃ g₀ : weierstrassKernel W L l.val, ∀ z, withPureCopies
        (markedInBasis l.val (n • r) base (mOneBasis l.val (n • r) (n • q) hs d)) g₀ z =
          heisenberg (e : ZMod l.val) (n : ZMod l.val) u c z)
    (y : ℕ → ℕ) (hy : Tendsto y atTop atTop)
    (r u : ℕ → ℕ) (b x D : ℕ → ℝ) (c a : ℝ)
    (hc : 0 < c) (haPos : 0 < a) (hD : Tendsto D atTop atTop)
    (bounds : ∀ᶠ t in atTop, 0 < r t ∧ 0 < y t ∧ ∀ p ∈ pool t, y t ≤ p)
    (budget : ∀ᶠ t in atTop, 8 * (r t * u t) ≤ (pool t).card ∧
      (∀ p ∈ pool t, b t ≤ 1 / (p:ℝ)) ∧ 0 ≤ x t ∧ x t ≤ 1 ∧
      x t ≤ u t * b t ∧ c * D t ^ (-a / 2) ≤ (x t / 2) ^ (r t)) :

    ∃ (fields : ℕ → IntermediateField K L)
      (fin : ∀ t, FiniteDimensional K (fields t))
      (normal : ∀ t, Normal K (fields t)),
    (∀ t, ground t ≤ fields t) ∧
    let M := fun t => ↥(fields t)
    letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
    letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
    letI : ∀ t, Fintype (M t ≃ₐ[K] M t) := fun t => Fintype.ofFinite _
    ∃ (Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
      (hQ : ∀ t, N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R)
      (β : ∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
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
        tensorAction (2*r₀) (markMatrix (fun j : PairIndex I => j.val.1) (fun j => j.val.2) (e:ℂ) (n:ℂ) u₀ c₀) v ∈
          markedStage r₀ w (H t) (ε t) (j t) := by
  letI : ∀ t, Finite (killedBy (N t) El) := fun t =>
    Nat.finite_of_card_ne_zero (by rw [ha _ (NeZero.ne (N t))]; exact pow_ne_zero _ (NeZero.ne _))
  choose fields hf using fun t => exists_column_field G B (N t) R i π hi hπ hex
    (div _ (NeZero.pos _)) b₀ (ground t)
  letI fin := fun t => (hf t).1
  letI normal := fun t => (hf t).2.1
  choose Q hpoint using fun t => (hf t).2.2.2
  refine ⟨fields, fin, normal, fun t => (hf t).2.2.1, ?_⟩
  intro M
  letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
  letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
  letI : ∀ t, Fintype (M t ≃ₐ[K] M t) := fun t => Fintype.ofFinite _
  refine ⟨Q, fun t => (hpoint t).1, ?_⟩
  exact markedStage_stable_of_galois W exp Λ hexp hinj exactness ha G B e n hn R i π hi hπ
    hex div b₀ hb₀ r₀ w H ε j l pool hH hp many (M := M) hq hd base Q
    (fun t => (hpoint t).1) (fun t => (hpoint t).2.1) (fun t => (hpoint t).2.2)
    image y hy r u b x D c a hc haPos hD bounds budget

end Q484.Height
