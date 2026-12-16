import Q484.JointCrystal.CurveGalois
import Q484.Height.WordPool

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
  (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
  (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
  (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
  (ha : ∀ m : ℕ, m ≠ 0 → Nat.card (killedBy m (Point (W.baseChange L))) = m ^ 2)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (G B B₀ : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B] [GrpObj B₀] [IsCommMonObj B₀]

local notation "El" => Point (W.baseChange L)
local notation "BaseCoord" => algebraicBettiBasis W L exp Λ hexp hinj exactness
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))

local instance poolPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩

theorem curve_galois_column_pool (k : ℕ) (n e : ℤ) (hn : n ≠ 0)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (M : ℕ → Type) [∀ t, Field (M t)] [∀ t, Algebra K (M t)] [∀ t, Algebra (M t) L]
    [∀ t, IsScalarTower K (M t) L] [∀ t, Normal K (M t)]
    (N : ℕ → ℕ) [∀ t, NeZero (N t)]
    (Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
    (hQ : ∀ t, N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R)
    (onto : ∀ t, Function.Surjective (torsionProjection (N t) (towerPoints K (M t) L G)))
    (β₀ : ∀ t, killedBy (N t) (schemePoints B₀ (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
    (β : ∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
    (i : (PairIndex I → Additive Lˣ) →+ ExtPts) (π : ExtPts →+ (I → El))
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hex : ∀ y, π y = 0 ↔ ∃ z, i z = y)
    (div : ∀ m : ℕ, 0 < m → Function.Surjective (fun a : El => m • a))
    (b₂ : schemePoints B₀ (Over.mk (fieldSpecMap K L)) ≃+ Point (W₀.baseChange L))
    (hb₂ : ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W₀ L l.val) y, b₂ (g • y) = g • b₂ y)
    (b₀ : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ El)
    (hb₀ : ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) y, b₀ (g • y) = g • b₀ y)
    (pool : ℕ → Finset ℕ) [∀ t, ∀ p : ↥(pool t), Fact p.val.Prime]
    (y : ℕ → ℕ) (hy : Tendsto y atTop atTop)
    (lower : ∀ᶠ t in atTop, ∀ p ∈ pool t, y t ≤ p)
    (hd : ∀ t, ∀ p : ↥(pool t), p.val ∣ N t)
    (image : ∀ᶠ l : Nat.Primes in cofinite,
      let r := restrictPoints G (fieldPointArrow K L) R
      ∀ (base : ∀ g : curveKernelPair W W₀ L l.val, g • (n • r) = n • r),
      ∃ (q : ExtPts) (hs : l.val • q = n • r) (d : killedBy l.val ExtPts ≃+ TorsionCoords I l.val),
      (∀ z, (d z).1 = coordinateKilledBy l.val I (BaseCoord l.val l.property.ne_zero (ha _ l.property.ne_zero))
        (torsionProjection l.val π z)) ∧
      (∀ w, d (torsionProjection l.val i w) = (0,coordinateKilledBy l.val (PairIndex I)
        (bettiRoot l.val (canonicalRoot L l.val l.property.ne_zero)
          (canonicalRoot_primitive L l.val l.property.ne_zero)) w)) ∧
      ∀ u c, ∃ gaux : curveKernelPair W W₀ L l.val, ∀ z, withPureCopies
        (markedInBasis l.val (n • r) base (mOneBasis l.val (n • r) q hs d)) gaux z =
          heisenberg (e : ZMod l.val) (n : ZMod l.val) u c z) :
    ∃ (b : ∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t)),
    (∀ t z, (b t z).1 = coordinateKilledBy (N t) I
      (BaseCoord (N t) (NeZero.ne (N t)) (ha _ (NeZero.ne (N t))))
      (torsionProjection (N t) π (torsionProjection (N t) (towerPoints K (M t) L G) z))) ∧
    (∀ t z w, torsionProjection (N t) (towerPoints K (M t) L G) z = torsionProjection (N t) i w →
      (b t z).2 = coordinateKilledBy (N t) (PairIndex I) (canonicalBettiRoot L (N t) (NeZero.ne (N t))) w) ∧
    ∀ᶠ t in atTop, ∀ p : ↥(pool t), (n : ZMod p.val) ≠ 0 ∧
      ∀ (u : I → ZMod p.val × ZMod p.val) (c : PairIndex I → ZMod p.val),
      ∃ g : M t ≃ₐ[K] M t, ∀ x, reduceRepresentation (hd t p) (wordRepresentation k
        (columnProduct (columnLinear (N t) _ (Q t) (hQ t)
          (fun g : M t ≃ₐ[K] M t => smul_extendPoints g R) (b t)) (doublePure (N t) (β₀ t) (β t)))) g x =
        (Matrix.of fun a a' : MarkWord I (PairIndex I) k =>
          ∏ s, markFieldMatrix (fun j : PairIndex I => j.val.1) (fun j => j.val.2)
            (e : ZMod p.val) (n : ZMod p.val) u c (a s) (a' s)).mulVec x := by
  choose b act using fun t => curve_galois_column_image W W₀ exp Λ hexp hinj exactness ha G B B₀
    (N t) k n R (Q t) (hQ t) (onto t) (β₀ t) (β t) i π hi hπ hex div b₂ hb₂ b₀ hb₀
  refine ⟨b,fun t => (act t).1,fun t => (act t).2.1,?_⟩
  filter_upwards [pool_cofinite pool y hy lower image,
    pool_cofinite pool y hy lower (cofinite_cast n hn)] with t ht hn'
  intro p
  let r := restrictPoints G (fieldPointArrow K L) R
  have base (g : curveKernelPair W W₀ L p.val) : g • (n • r) = n • r := by
    rw [smul_comm g n]
    exact congrArg (fun z => n • z) (smul_extendPoints g.val R)
  obtain ⟨q,hs,d,ab,tor,full⟩ := ht p base
  exact ⟨hn' p,(act t).2.2 p.val (hd t p) (hn' p) base _ _ hs d ab tor full⟩

end Q484.JointCrystal


