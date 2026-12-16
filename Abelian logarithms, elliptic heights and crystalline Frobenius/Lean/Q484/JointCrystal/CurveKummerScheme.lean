import Q484.JointCrystal.ActualCurvePool
import Q484.JointCrystal.CurveKummerCompact
import Q484.Height.GeometricPoincare

open CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction weierstrassKernelUnits
open Filter

variable {I K L : Type} [LinearOrder I] [Fintype I]
  [Field K]  [Field L] [Algebra K L] 
  [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  [CharZero L] [DecidableEq K] (W W₀ : WeierstrassCurve.Affine K) [W.IsElliptic]
  (d₀ : CurveBetti W₀ L) (d₁ : CurveBetti W L)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (G B B₀ : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B] [GrpObj B₀] [IsCommMonObj B₀]

local notation "El" => Point (W.baseChange L)
local notation "BaseCoord" => d₁.basis
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))

local instance CurveKummerSchemePrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩

set_option maxHeartbeats 4000000 in
theorem curveKummer_scheme (k : ℕ) (n : ℤ) (hn : n ≠ 0)
    (E : Matrix (Fin 2) (Fin 2) ℤ)
    (skew : ∀ i j, E i j = -E j i) (unit : IsUnit E.det)
    (P : I → W.Point) (tower : Nat.Primes → ℕ → I → El)
    (start : ∀ l j, l.val • tower l 0 j = weierstrassBasePoint W L (P j))
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))

    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (u : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback u v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (b₀ : schemePoints B₀ (Over.mk (fieldSpecMap K L)) ≃+ Point (W₀.baseChange L))
    (b₁ : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
    (hb₀ : letI := weierstrassAction W₀ L
           ∀ (g : L ≃ₐ[K] L) y, b₀ (g • y) = g • b₀ y)
    (hb₁ : letI := weierstrassAction W L
           ∀ (g : L ≃ₐ[K] L) y, b₁ (g • y) = g • b₁ y)
    (incMap : ∀ j, Additive Lˣ →+ schemePoints (S j) (Over.mk (fieldSpecMap K L)))
    (onto : ∀ j, Function.Surjective (b₁.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))))
    (inj : ∀ j, Function.Injective (incMap j))
    (hex : ∀ j y, b₁ (mapFieldPoints (L := L) (f j) y) = 0 ↔ ∃ z, incMap j z = y)
    (inc : ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) j z, incMap j (g • z) = g • incMap j z)
    (proj : ((fun k => b₁ (mapFieldPoints (u ≫ Pi.π (fun _ : I => B) k)
      (restrictPoints G (fieldPointArrow K L) R)))) =
      fun j => weierstrassBasePoint W L (P j))
    (e : ∀ l : Nat.Primes, killedBy l.val El →+ (killedBy l.val El →+ killedBy l.val (Additive Lˣ)))
    (alt : ∀ l v, e l v v = 0)
    (comparison : ∀ l : Nat.Primes, ∀ (x y : killedBy l.val El),
      x.val = (periodTower W L d₁.exp d₁.Λ d₁.hexp d₁.hinj d₁.exactness d₁.ha).val l 0 0 →
      y.val = (periodTower W L d₁.exp d₁.Λ d₁.hexp d₁.hinj d₁.exactness d₁.ha).val l 0 1 →
      algebraMap L ℂ (((e l x y).val.toMul) : L) =
        Complex.exp (2 * Real.pi * Complex.I * ((-E 0 1 : ℤ) : ℂ) / l.val))
    (weil : ∀ l : Nat.Primes, ∀ (g : (weierstrassKernel W L l.val)) v w, torsionTranslate l.val g (e l v w) =
      e l (torsionTranslate l.val g v) (torsionTranslate l.val g w))
    (D : ∀ l : Nat.Primes, ∀ j : PairIndex I, RigidFrame l.val (weierstrassBasePoint W L (P j.val.2))
      ⟨tower l 0 j.val.2, start l j.val.2⟩
      (weierstrassKernel_base W L l.val (P j.val.2)) (incMap j) (b₁.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))) (e l))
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
    (step : ∀ m k i, m.val • tower m (k+1) i = tower m k i)
    (div : ∀ m : ℕ, 0 < m → Function.Surjective (fun a : El => m • a))
    (ho : letI : TopologicalSpace El := ⊥
          IsOpen ((adelicKummerMap W L P tower start step).range : Set (adelicTate I El)))
    (M : ℕ → Type) [∀ t, Field (M t)] [∀ t, Algebra K (M t)] [∀ t, Algebra (M t) L]
    [∀ t, IsScalarTower K (M t) L] [∀ t, Normal K (M t)]
    (N : ℕ → ℕ) [∀ t, NeZero (N t)]
    (Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
    (hQ : ∀ t, N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R)
    (ontoG : ∀ t, Function.Surjective (torsionProjection (N t) (towerPoints K (M t) L G)))
    (ontoB : ∀ t, Function.Surjective (torsionProjection (N t) (towerPoints K (M t) L B₀)))
    (ontoC : ∀ t, Function.Surjective (torsionProjection (N t) (towerPoints K (M t) L B)))
    (pool : ℕ → Finset ℕ) [∀ t, ∀ p : ↥(pool t), Fact p.val.Prime]
    (y : ℕ → ℕ) (hy : Tendsto y atTop atTop)
    (lower : ∀ᶠ t in atTop, ∀ p ∈ pool t, y t ≤ p)
    (hd : ∀ t, ∀ p : ↥(pool t), p.val ∣ N t) :
    CurveBases G B B₀ I k (-E 0 1) R M N Q hQ pool hd
      (let π := fun j => b₁.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
       let φ := (schemeFibreEquiv (L := L) f u v sq).trans
         (fibreChange b₁ (fun j => mapFieldPoints (L := L) (f j)))
       BettiMatch W W₀ d₀ d₁ G B B₀ M N b₀ b₁
         (realizedInjection π incMap hex φ) (realizedProjection π φ)) := by
  let π := fun j => b₁.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
  let φ := (schemeFibreEquiv (L := L) f u v sq).trans
    (fibreChange b₁ (fun j => mapFieldPoints (L := L) (f j)))
  have hb (l : Nat.Primes) (g : weierstrassKernel W L l.val) (y) :
      b₁ (g • y) = g • b₁ y := hb₁ g.val y
  have pr := fun l : Nat.Primes =>
    fibreChange_comm b₁ (fun j => mapFieldPoints (L := L) (f j)) (hb l)
      (fun (σ : weierstrassKernel W L l.val) j x => mapFieldPoints_smul (f j) σ.val x)
  have equivariance : ∀ l : Nat.Primes, letI := fibreGalois π (pr l)
                      ∀ (g : weierstrassKernel W L l.val) y, φ (g • y) = g • φ y :=
    fun l g y => (congrArg (fibreChange b₁ (fun j => mapFieldPoints (L := L) (f j)))
       (schemeFibreEquiv_smul f u v sq (weierstrassKernel W L l.val) g y)).trans
         (fibreChange_smul b₁ (fun j => mapFieldPoints (L := L) (f j)) (hb l)
           (fun (σ : weierstrassKernel W L l.val) j x => mapFieldPoints_smul (f j) σ.val x)
           g (schemeFibreEquiv f u v sq y))
  refine actual_curve_pool W W₀ d₀ d₁ G B B₀ k n hn E skew unit P tower start R
    (fun j => schemePoints (S j) (Over.mk (fieldSpecMap K L))) incMap π onto inj hex
    inc pr φ equivariance proj e alt ?_ weil (fun l j => (D l j).toRigidPull)
    r s opened hr hs step div (curveKummer_discrete_index d₁.ha _ ho)
    M N Q hQ ontoG ontoB ontoC b₀ b₁ hb₀ hb₁ pool y hy lower hd
  intro l
  rw [map_neg]
  let period := algebraicPeriod W L d₁.exp d₁.Λ d₁.hexp d₁.hinj d₁.exactness
    l.val l.property.ne_zero (d₁.ha _ l.property.ne_zero)
  change ((e l (period (1,0)) (period (0,1))).val.toMul⁻¹)⁻¹ = _
  rw [inv_inv]
  exact complexRoot_descend_exp l.val _ (canonicalRoot_spec L l.val l.property.ne_zero) _ _
    (comparison l _ _
      (periodTower_fst W L d₁.exp d₁.Λ d₁.hexp d₁.hinj d₁.exactness d₁.ha l).symm
      (periodTower_snd W L d₁.exp d₁.Λ d₁.hexp d₁.hinj d₁.exactness d₁.ha l).symm)

end Q484.JointCrystal



