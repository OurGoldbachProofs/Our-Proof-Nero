import Q484.JointCrystal.CurvePurePair
import Q484.JointCrystal.CurvePure
import Q484.Height.PoolCofinite
import Q484.Height.CofiniteCast

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.JointCrystal
open Q484.Height Q484.Crystal WeierstrassCurve.Affine Q484.Geometry Q484.Readout Filter
attribute [local instance] primeFact
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {D E : WeierstrassCurve.Affine K}

set_option maxHeartbeats 1200000 in
theorem curveTowerPool (d : CurveBetti D L) (e : CurveBetti E L)
    (r s : (L ≃ₐ[K] L) →* (∀ p : Nat.Primes, (Mat2 ℤ_[p.val])ˣ))
    (image : (IsOpen (Set.range r) ∧ ∀ g h, s g * s h = s h * s g) ∨
      ∃ t : (L ≃ₐ[K] L) →* (∀ p : Nat.Primes, sameDet ℤ_[p.val]),
        IsOpen (Set.range t) ∧ ∀ g p, (t g p).val = (r g p,s g p))
    (hr : ∀ p : Nat.Primes, ∀ g, ∀ j : Fin 2,
      ellipticColumn E p (e.basis p.val p.property.ne_zero) g (if j = 0 then (1,0) else (0,1)) =
        ((glReduction p.val (r g p)).val 0 j,(glReduction p.val (r g p)).val 1 j))
    (hs : ∀ p : Nat.Primes, ∀ g, ∀ j : Fin 2,
      ellipticColumn D p (d.basis p.val p.property.ne_zero) g (if j = 0 then (1,0) else (0,1)) =
        ((glReduction p.val (s g p)).val 0 j,(glReduction p.val (s g p)).val 1 j))
    (M : ℕ → Type) [∀ t, Field (M t)] [∀ t, Algebra K (M t)] [∀ t, Algebra (M t) L]
    [∀ t, IsScalarTower K (M t) L] [∀ t, Normal K (M t)]
    (B C : Over (Spec (.of K))) [GrpObj B] [IsCommMonObj B] [GrpObj C] [IsCommMonObj C]
    (N : ℕ → ℕ) [∀ t, NeZero (N t)]
    (ontoB : ∀ t, Function.Surjective (torsionProjection (N t) (towerPoints K (M t) L B)))
    (ontoC : ∀ t, Function.Surjective (torsionProjection (N t) (towerPoints K (M t) L C)))
    (b₀ : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (D.baseChange L))
    (b₁ : schemePoints C (Over.mk (fieldSpecMap K L)) ≃+ Point (E.baseChange L))
    (hb₀ : letI := weierstrassAction D L
           ∀ (g : L ≃ₐ[K] L) y, b₀ (g • y) = g • b₀ y)
    (hb₁ : letI := weierstrassAction E L
           ∀ (g : L ≃ₐ[K] L) y, b₁ (g • y) = g • b₁ y)
    (pool : ℕ → Finset ℕ) [∀ t, ∀ p : ↥(pool t), Fact p.val.Prime]
    (y : ℕ → ℕ) (hy : Tendsto y atTop atTop)
    (lower : ∀ᶠ t in atTop, ∀ p ∈ pool t, y t ≤ p)
    (hd : ∀ t, ∀ p : ↥(pool t), p.val ∣ N t) :
    ∃ (β : ∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+
        ZMod (N t) × ZMod (N t))
      (β₁ : ∀ t, killedBy (N t) (schemePoints C (Over.mk (fieldSpecMap K (M t)))) ≃+
        ZMod (N t) × ZMod (N t)),
      (∀ t z, β t z = d.basis (N t) (NeZero.ne _) (torsionProjection (N t)
        (b₀.toAddMonoidHom.comp (towerPoints K (M t) L B)) z)) ∧
      (∀ t z, β₁ t z = e.basis (N t) (NeZero.ne _) (torsionProjection (N t)
        (b₁.toAddMonoidHom.comp (towerPoints K (M t) L C)) z)) ∧
      ∀ᶠ t in atTop, ∀ p : ↥(pool t), ∀ A : Mat2 (ZMod p.val), A.det = 1 →
        ∃ g : M t ≃ₐ[K] M t, ∀ X : PureCopies (ZMod (N t)),
          (doublePure (N t) (β t) (β₁ t) g X).1.map (ZMod.castHom (hd t p) (ZMod p.val)) =
            X.1.map (ZMod.castHom (hd t p) (ZMod p.val)) ∧
          (doublePure (N t) (β t) (β₁ t) g X).2.map (ZMod.castHom (hd t p) (ZMod p.val)) =
            A * X.2.map (ZMod.castHom (hd t p) (ZMod p.val)) := by
  choose β β₁ act using fun t => curveTowerPair (M t) B C (N t) (NeZero.ne _) d e
    (ontoB t) (ontoC t) b₀ b₁ hb₀ hb₁
  have hp := curvePure E D (fun p => e.basis p.val p.property.ne_zero)
    (fun p => d.basis p.val p.property.ne_zero) r s image hr hs
  refine ⟨β,β₁,fun t => (act t).1,fun t => (act t).2.1,?_⟩
  filter_upwards [pool_cofinite pool y hy lower hp,
    pool_cofinite pool y hy lower (cofinite_cast 2 (by decide))] with t ht h2
  intro p A ha
  let l : Nat.Primes := ⟨p.val,Fact.out⟩
  have hn : (2 : ZMod p.val) ≠ 0 := by simpa using h2 p
  obtain ⟨g,hg⟩ := curveDoublePure_lift D E l (d.basis _ l.property.ne_zero)
    (e.basis _ l.property.ne_zero) A (ht p hn A ha)
  exact ⟨g.restrictNormal (M t),(act t).2.2 l (hd t p) g A hg⟩

end Q484.JointCrystal


