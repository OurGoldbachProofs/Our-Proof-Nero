import Q484.HeightFull.PurePool
import Q484.Height.ColumnPure
import Q484.Height.WordReduction

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.JointCrystal WeierstrassCurve.Affine Q484.Geometry Q484.Readout Filter
open Q484.Crystal Q484.Stopping Q484.Upper

variable {I : Type} [LinearOrder I]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]

theorem pure_column_action {D G : Type} [AddCommGroup D] [Group G] [DistribMulAction G D]
    {N p : ℕ} (h : p ∣ N)
    (ρ : G →* (MOneCoords I (ZMod N) ≃ₗ[ZMod N] MOneCoords I (ZMod N)))
    (β : killedBy N D ≃+ ZMod N × ZMod N) (A : (Mat2 (ZMod p))ˣ)
    (g : G) (act : ∀ X : PureCopies (ZMod N),
      (pureRepresentation N β g X).1.map (ZMod.castHom h (ZMod p)) =
        A.val * X.1.map (ZMod.castHom h (ZMod p)) ∧
      (pureRepresentation N β g X).2.map (ZMod.castHom h (ZMod p)) =
        A.val * X.2.map (ZMod.castHom h (ZMod p)))
    (x : Col I (PairIndex I) → ZMod p) :
    (splitPureCopies I (ZMod p)
      (reduceRepresentation h (columnProduct ρ (pureRepresentation N β)) g x)).2 =
    (A.val * (splitPureCopies I (ZMod p) x).2.1,
     A.val * (splitPureCopies I (ZMod p) x).2.2) := by
  obtain ⟨y,rfl⟩ := residueMap_surjective _ h x
  let σ := columnProduct ρ (pureRepresentation N β)
  have he : reduceRepresentation h σ g (residueMap _ h y) = residueMap _ h (σ g y) :=
    reduceAut_apply h (σ g) y
  rw [he]
  have hs := columnProduct_snd ρ (pureRepresentation N β) g y
  have ha := act (splitPureCopies I (ZMod N) y).2
  rw [← hs] at ha
  exact Prod.ext ha.1 ha.2

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {W : WeierstrassCurve.Affine K}

theorem pure_column_pool (d : CurveBetti W L) (opened : IsOpen (Set.range d.tate))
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
    (hd : ∀ t, ∀ p : ↥(pool t), p.val ∣ N t) 
    (ρ : ∀ t, (M t ≃ₐ[K] M t) →* (MOneCoords I (ZMod (N t)) ≃ₗ[ZMod (N t)] MOneCoords I (ZMod (N t)))) :
    let σ := fun t => columnProduct (ρ t) (pureRepresentation (N t) (β t))
    ∀ᶠ t in atTop, ∀ p : ↥(pool t), ∀ A : (Mat2 (ZMod p.val))ˣ,
    ∃ g : M t ≃ₐ[K] M t,
      (∀ x, (splitPureCopies I (ZMod p.val) (reduceRepresentation (hd t p) (σ t) g x)).2 =
        (A.val * (splitPureCopies I (ZMod p.val) x).2.1,
         A.val * (splitPureCopies I (ZMod p.val) x).2.2)) ∧
      ∀ k x, reduceRepresentation (hd t p) (wordRepresentation k (σ t)) g x =
        (Matrix.of fun i j : MarkWord I (PairIndex I) k =>
          ∏ s, LinearMap.toMatrix' (reduceRepresentation (hd t p) (σ t) g).toLinearMap
            (i s) (j s)).mulVec x := by
  intro σ
  filter_upwards [pure_full_pool d opened B M N b hb β pool y hy lower hd] with t ht
  intro p A
  obtain ⟨g,hg⟩ := ht p A
  exact ⟨g,pure_column_action (hd t p) (ρ t) (β t) A g hg,
    fun k => wordRepresentation_reduce k (σ t) (hd t p) g⟩

end Q484.Height
