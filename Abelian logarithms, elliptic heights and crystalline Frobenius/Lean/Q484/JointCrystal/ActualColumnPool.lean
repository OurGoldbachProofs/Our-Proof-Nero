import Q484.JointCrystal.CurveGaloisPool
import Q484.JointCrystal.CurveTowerPool
import Q484.JointCrystal.CurveStableData

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction
open Filter

variable {I K L : Type} [LinearOrder I] [Fintype I]
  [Field K]  [Field L] [Algebra K L] 
  [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  (W W₀ : WeierstrassCurve.Affine K)
  (d₀ : CurveBetti W₀ L) (d₁ : CurveBetti W L)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (G B B₀ : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B] [GrpObj B₀] [IsCommMonObj B₀]

local notation "El" => Point (W.baseChange L)
local notation "BaseCoord" => d₁.basis
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))

local instance ActualColumnPoolPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩

def BettiMatch
    (M : ℕ → Type) [∀ t, Field (M t)] [∀ t, Algebra K (M t)] [∀ t, Algebra (M t) L]
    [∀ t, IsScalarTower K (M t) L] (N : ℕ → ℕ) [∀ t, NeZero (N t)]
    (b₀ : schemePoints B₀ (Over.mk (fieldSpecMap K L)) ≃+ Point (W₀.baseChange L))
    (b₁ : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
    (i : (PairIndex I → Additive Lˣ) →+ ExtPts) (π : ExtPts →+ (I → El))
    (β₀ : ∀ t, killedBy (N t) (schemePoints B₀ (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
    (β : ∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
    (b : ∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t)) : Prop :=
  (∀ t z, β₀ t z = d₀.basis (N t) (NeZero.ne _) (torsionProjection (N t)
    (b₀.toAddMonoidHom.comp (towerPoints K (M t) L B₀)) z)) ∧
  (∀ t z, β t z = d₁.basis (N t) (NeZero.ne _) (torsionProjection (N t)
    (b₁.toAddMonoidHom.comp (towerPoints K (M t) L B)) z)) ∧
  (∀ t z, (b t z).1 = coordinateKilledBy (N t) I (d₁.basis (N t) (NeZero.ne _))
    (torsionProjection (N t) π (torsionProjection (N t) (towerPoints K (M t) L G) z))) ∧
  (∀ t z w, torsionProjection (N t) (towerPoints K (M t) L G) z = torsionProjection (N t) i w →
    (b t z).2 = coordinateKilledBy (N t) (PairIndex I) (canonicalBettiRoot L (N t) (NeZero.ne _)) w)

def CurveBases (I : Type) [LinearOrder I] [Fintype I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (k : ℕ) (e : ℤ) (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (M : ℕ → Type) [∀ t, Field (M t)] [∀ t, Algebra K (M t)]
    (N : ℕ → ℕ) [∀ t, NeZero (N t)]
    (Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
    (hQ : ∀ t, N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R)
    (pool : ℕ → Finset ℕ) [∀ t, ∀ p : ↥(pool t), Fact p.val.Prime]
    (hd : ∀ t, ∀ p : ↥(pool t), p.val ∣ N t)
    (valid : (∀ t, killedBy (N t) (schemePoints B₀ (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t)) →
      (∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t)) →
      (∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t)) → Prop) : Prop :=
  ∃ (β₀ : ∀ t, killedBy (N t) (schemePoints B₀ (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
    (β : ∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
    (b : ∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t)),
    valid β₀ β b ∧ ∀ᶠ t in atTop, Nonempty (ActualColumnImage I k e (pool t) (hd t)
      (wordRepresentation k (columnProduct (columnLinear (N t) _ (Q t) (hQ t)
        (fun g : M t ≃ₐ[K] M t => smul_extendPoints g R) (b t)) (doublePure (N t) (β₀ t) (β t)))))

set_option maxHeartbeats 2400000 in
theorem actual_column_pool (k : ℕ) (n e : ℤ) (hn : n ≠ 0)
    (r s : (L ≃ₐ[K] L) →* (∀ p : Nat.Primes, (Mat2 ℤ_[p.val])ˣ))
    (opened : (IsOpen (Set.range r) ∧ ∀ g h, s g * s h = s h * s g) ∨
      ∃ t : (L ≃ₐ[K] L) →* (∀ p : Nat.Primes, sameDet ℤ_[p.val]),
        IsOpen (Set.range t) ∧ ∀ g p, (t g p).val = (r g p,s g p))
    (hr : ∀ p : Nat.Primes, ∀ g, ∀ j : Fin 2,
      ellipticColumn W p (d₁.basis p.val p.property.ne_zero) g (if j = 0 then (1,0) else (0,1)) =
        ((glReduction p.val (r g p)).val 0 j,(glReduction p.val (r g p)).val 1 j))
    (hs : ∀ p : Nat.Primes, ∀ g, ∀ j : Fin 2,
      ellipticColumn W₀ p (d₀.basis p.val p.property.ne_zero) g (if j = 0 then (1,0) else (0,1)) =
        ((glReduction p.val (s g p)).val 0 j,(glReduction p.val (s g p)).val 1 j))
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (M : ℕ → Type) [∀ t, Field (M t)] [∀ t, Algebra K (M t)] [∀ t, Algebra (M t) L]
    [∀ t, IsScalarTower K (M t) L] [∀ t, Normal K (M t)]
    (N : ℕ → ℕ) [∀ t, NeZero (N t)]
    (Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
    (hQ : ∀ t, N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R)
    (onto : ∀ t, Function.Surjective (torsionProjection (N t) (towerPoints K (M t) L G)))
    (i : (PairIndex I → Additive Lˣ) →+ ExtPts) (π : ExtPts →+ (I → El))
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hex : ∀ y, π y = 0 ↔ ∃ z, i z = y)
    (div : ∀ m : ℕ, 0 < m → Function.Surjective (fun a : El => m • a))
    (ontoB : ∀ t, Function.Surjective (torsionProjection (N t) (towerPoints K (M t) L B₀)))
    (ontoC : ∀ t, Function.Surjective (torsionProjection (N t) (towerPoints K (M t) L B)))
    (b₀ : schemePoints B₀ (Over.mk (fieldSpecMap K L)) ≃+ Point (W₀.baseChange L))
    (b₁ : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
    (hb₀ : letI := weierstrassAction W₀ L
           ∀ (g : L ≃ₐ[K] L) y, b₀ (g • y) = g • b₀ y)
    (hb₁ : letI := weierstrassAction W L
           ∀ (g : L ≃ₐ[K] L) y, b₁ (g • y) = g • b₁ y)
    (pool : ℕ → Finset ℕ) [∀ t, ∀ p : ↥(pool t), Fact p.val.Prime]
    (y : ℕ → ℕ) (hy : Tendsto y atTop atTop)
    (lower : ∀ᶠ t in atTop, ∀ p ∈ pool t, y t ≤ p)
    (hd : ∀ t, ∀ p : ↥(pool t), p.val ∣ N t)
    (image : ∀ᶠ l : Nat.Primes in cofinite,
      let r := restrictPoints G (fieldPointArrow K L) R
      ∀ (base : ∀ g : curveKernelPair W W₀ L l.val, g • (n • r) = n • r),
      ∃ (q : ExtPts) (hs : l.val • q = n • r) (d : killedBy l.val ExtPts ≃+ TorsionCoords I l.val),
      (∀ z, (d z).1 = coordinateKilledBy l.val I (BaseCoord l.val l.property.ne_zero)
        (torsionProjection l.val π z)) ∧
      (∀ w, d (torsionProjection l.val i w) = (0,coordinateKilledBy l.val (PairIndex I)
        (bettiRoot l.val (canonicalRoot L l.val l.property.ne_zero)
          (canonicalRoot_primitive L l.val l.property.ne_zero)) w)) ∧
      ∀ u c, ∃ gaux : curveKernelPair W W₀ L l.val, ∀ z, withPureCopies
        (markedInBasis l.val (n • r) base (mOneBasis l.val (n • r) q hs d)) gaux z =
          heisenberg (e : ZMod l.val) (n : ZMod l.val) u c z) :
    CurveBases G B B₀ I k e R M N Q hQ pool hd
      (BettiMatch W W₀ d₀ d₁ G B B₀ M N b₀ b₁ i π) := by
  obtain ⟨β₀,β,hβ₀,hβ,hp⟩ := curveTowerPool d₀ d₁ r s opened hr hs M B₀ B N
    ontoB ontoC b₀ b₁ hb₀ hb₁ pool y hy lower hd
  obtain ⟨b,hb,kt,hm⟩ := curve_galois_column_pool W W₀ d₁.exp d₁.Λ d₁.hexp d₁.hinj
    d₁.exactness d₁.ha G B B₀ k n e hn R M N Q hQ onto β₀ β i π hi hπ hex div
    b₀ (fun _ g => hb₀ g.val) b₁ (fun _ g => hb₁ g.val) pool y hy lower hd image
  refine ⟨β₀,β,b,⟨hβ₀,hβ,hb,kt⟩,?_⟩
  filter_upwards [hm,hp] with t ht htp
  exact ⟨{
    E := schemePoints B (Over.mk (fieldSpecMap K (M t)))
    D := schemePoints B₀ (Over.mk (fieldSpecMap K (M t)))
    Y := schemePoints G (Over.mk (fieldSpecMap K (M t)))
    P := restrictPoints G (fieldPointArrow K (M t)) R
    Q := Q t
    hQ := hQ t
    fixed := fun g => smul_extendPoints g R
    b := b t
    β₀ := β₀ t
    β := β t
    n := n
    word := rfl
    marks := ht
    cols := htp }⟩

end Q484.JointCrystal





