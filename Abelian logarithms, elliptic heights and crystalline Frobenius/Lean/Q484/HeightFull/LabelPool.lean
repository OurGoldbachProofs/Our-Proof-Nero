import Q484.HeightFull.LabelImage
import Q484.HeightFull.LabelFixed
import Q484.Height.WordPool

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction
open Filter

variable {I K L : Type} [LinearOrder I] [Fintype I]
  [Field K]  [Field L] [Algebra K L] 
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

local instance labelPoolFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩

theorem galois_label_pool (n e : ℤ) (hn : n ≠ 0)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (M : ℕ → Type) [∀ t, Field (M t)] [∀ t, Algebra K (M t)] [∀ t, Algebra (M t) L]
    [∀ t, IsScalarTower K (M t) L] [∀ t, Normal K (M t)]
    (N : ℕ → ℕ) [∀ t, NeZero (N t)]
    (Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
    (hQ : ∀ t, N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R)
    (onto : ∀ t, Function.Surjective (torsionProjection (N t) (towerPoints K (M t) L G)))
    (onto₀ : ∀ t, Function.Surjective (torsionProjection (N t) (towerPoints K (M t) L B)))
    (i : (PairIndex I → Additive Lˣ) →+ ExtPts) (π : ExtPts →+ (I → El))
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hex : ∀ y, π y = 0 ↔ ∃ z, i z = y)
    (div : ∀ m : ℕ, 0 < m → Function.Surjective (fun a : El => m • a))
    (b₀ : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ El)
    (hb₀ : ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) y, b₀ (g • y) = g • b₀ y)
    (pool : ℕ → Finset ℕ) [∀ t, ∀ p : ↥(pool t), Fact p.val.Prime]
    (y : ℕ → ℕ) (hy : Tendsto y atTop atTop)
    (lower : ∀ᶠ t in atTop, ∀ p ∈ pool t, y t ≤ p)
    (hd : ∀ t, ∀ p : ↥(pool t), p.val ∣ N t)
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
      ∀ u c, ∃ gaux : weierstrassKernel W L l.val, ∀ z, withPureCopies
        (markedInBasis l.val (n • r) base (mOneBasis l.val (n • r) (n • q) hs d)) gaux z =
          heisenberg (e : ZMod l.val) (n : ZMod l.val) u c z) :
    ∃ (β : ∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
      (b : ∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t)),
    ∀ᶠ t in atTop, ∀ p : ↥(pool t), (n : ZMod p.val) ≠ 0 ∧
      ∀ (u : I → ZMod p.val × ZMod p.val) (c : PairIndex I → ZMod p.val),
      ∃ g : M t ≃ₐ[K] M t,
        (∀ z : killedBy p.val (schemePoints B (Over.mk (fieldSpecMap K (M t)))), g • z.val = z.val) ∧
        ∀ m Y, columnSplit I p.val (reduceRepresentation (hd t p)
          (columnProduct (columnLinear (N t) _ (Q t) (hQ t)
            (fun g : M t ≃ₐ[K] M t => smul_extendPoints g R) (b t))
            (pureRepresentation (N t) (β t))) g ((columnSplit I p.val).symm (m,Y))) =
          (mOneAct (e : ZMod p.val) 1 u c m,Y) := by
  choose β b act using fun t => galois_label_image W exp Λ hexp hinj exactness ha G B
    (N t) n R (Q t) (hQ t) (onto t) (onto₀ t) i π hi hπ hex div b₀ hb₀
  refine ⟨β,b,?_⟩
  filter_upwards [pool_cofinite pool y hy lower image,
    pool_cofinite pool y hy lower (cofinite_cast n hn)] with t ht hn'
  intro p
  obtain ⟨q,d,hs,base,ab,tor,full⟩ := ht p
  refine ⟨hn' p,?_⟩
  intro u c
  obtain ⟨g,hg⟩ := act t p.val (hd t p) (hn' p) base _ _ hs d ab tor full u c
  refine ⟨g,label_fixed (hd t p) (columnLinear (N t) _ (Q t) (hQ t)
    (fun g : M t ≃ₐ[K] M t => smul_extendPoints g R) (b t)) (β t) g ?_,hg⟩
  intro x
  have he := congrArg Prod.snd (hg (columnSplit I p.val x).1 (columnSplit I p.val x).2)
  rw [Prod.mk.eta,LinearEquiv.symm_apply_apply] at he
  exact he

end Q484.Height
