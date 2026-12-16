import Q484.HeightFull.PureImage
import Q484.JointCrystal.CurveTate
import Q484.Height.PoolCofinite

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.JointCrystal WeierstrassCurve.Affine Q484.Geometry Q484.Readout Filter

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {W : WeierstrassCurve.Affine K}

local instance purePrimeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem pure_full_pool (d : CurveBetti W L) (opened : IsOpen (Set.range d.tate))
    (B : Over (Spec (.of K))) [GrpObj B] [IsCommMonObj B]
    (M : ℕ → Type) [∀ t, Field (M t)] [∀ t, Algebra K (M t)] [∀ t, Algebra (M t) L]
    [∀ t, IsScalarTower K (M t) L] [∀ t, Normal K (M t)]
    (N : ℕ → ℕ) [∀ t, NeZero (N t)]
    (b : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
    (hb : letI := weierstrassAction W L
          ∀ (g : L ≃ₐ[K] L) y, b (g • y) = g • b y)
    (β : ∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+
      ZMod (N t) × ZMod (N t))
    (pool : ℕ → Finset ℕ) [∀ t, ∀ p : ↥(pool t), Fact p.val.Prime]
    (y : ℕ → ℕ) (hy : Tendsto y atTop atTop)
    (lower : ∀ᶠ t in atTop, ∀ p ∈ pool t, y t ≤ p)
    (hd : ∀ t, ∀ p : ↥(pool t), p.val ∣ N t) :
    ∀ᶠ t in atTop, ∀ p : ↥(pool t), ∀ A : (Mat2 (ZMod p.val))ˣ,
    ∃ g : M t ≃ₐ[K] M t, ∀ X : PureCopies (ZMod (N t)),
      (pureRepresentation (N t) (β t) g X).1.map (ZMod.castHom (hd t p) (ZMod p.val)) =
        A.val * X.1.map (ZMod.castHom (hd t p) (ZMod p.val)) ∧
      (pureRepresentation (N t) (β t) g X).2.map (ZMod.castHom (hd t p) (ZMod p.val)) =
        A.val * X.2.map (ZMod.castHom (hd t p) (ZMod p.val)) := by
  have full : ∀ᶠ p : Nat.Primes in cofinite, ∀ A : (Mat2 (ZMod p.val))ˣ,
      ∃ g : L ≃ₐ[K] L, d.finiteMatrix p.val p.property.ne_zero g = A.val := by
    filter_upwards [weierstrass_pure_open W
      (fun p => d.basis p.val p.property.ne_zero) d.tate opened d.tate_compare] with p hp
    intro A
    obtain ⟨g,hg⟩ := hp A
    refine ⟨g,?_⟩
    have he := congrArg Prod.fst (hg 1 1)
    simp only [mul_one] at he
    exact he
  filter_upwards [pool_cofinite pool y hy lower full] with t ht
  intro p A
  exact pure_full_image d B b hb (β t) (hd t p) (ht p) A

end Q484.Height
