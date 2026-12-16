import Q484.JointCrystal.ActualCurveFields
import Q484.JointCrystal.CurveTorusInjection
import Q484.JointCrystal.CurveZariskiCost
import Q484.JointCrystal.CurveLocalOnto
import Q484.JointCrystal.CurveFieldTorusGalois
open CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height Q484.Division
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction weierstrassKernelUnits
open Filter Q484.Mixed Q484.Projection.ProjectiveChart

variable {I K L : Type} [LinearOrder I] [Fintype I]
  [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L] 
  [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  [CharZero L] [DecidableEq K] (W W₀ : WeierstrassCurve.Affine K) [W.IsElliptic]
  [Algebra K ℂ] [IsScalarTower K L ℂ]
  (reference : CurvePresentation W₀ L) (moving : CurvePresentation W L)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
  [LocallyOfFiniteType G.hom]

local notation "d₀" => reference.betti
local notation "d₁" => moving.betti
local notation "B" => moving.A.variety
local notation "B₀" => reference.A.variety
local notation "b₀" => reference.b
local notation "b₁" => moving.b

local notation "El" => Point (W.baseChange L)
local notation "BaseCoord" => moving.betti.basis
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))

local instance arithmeticPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩

set_option maxHeartbeats 8800000 in
theorem actual_curve_arithmetic (k : ℕ) (n : ℤ) (hn : n ≠ 0)
    (E : Matrix (Fin 2) (Fin 2) ℤ)
    (skew : ∀ i j, E i j = -E j i) (unit : IsUnit E.det)
    (P : I → W.Point)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))

    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (u : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback u v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (hb₀ : letI := weierstrassAction W₀ L
           ∀ (g : L ≃ₐ[K] L) y, b₀ (g • y) = g • b₀ y)
    (hb₁ : letI := weierstrassAction W L
           ∀ (g : L ≃ₐ[K] L) y, b₁ (g • y) = g • b₁ y)
    [GrpObj (schemeTorus K Unit)] [IsCommMonObj (schemeTorus K Unit)]
    (comult :
      schemeTorusPoints K (torusRing K Bool) Unit
          (fun _ => curveUniversalUnits K true * curveUniversalUnits K false) =
      schemeTorusPoints K (torusRing K Bool) Unit (fun _ => curveUniversalUnits K true) *
      schemeTorusPoints K (torusRing K Bool) Unit (fun _ => curveUniversalUnits K false))
    (i : ∀ j, schemeTorus K Unit ⟶ S j) [∀ j, Mono (i j)] [∀ j, IsMonHom (i j)]
    (zero : ∀ j, i j ≫ f j = 1)
    (ex : ∀ j U (a : U ⟶ S j), a ≫ f j = 1 → ∃ b, b ≫ i j = a)
    {J : Type} [Fintype J]
    (emb : moving.A.variety.left ⟶ space J K) [IsClosedImmersion emb]
    (hemb : emb ≫ projection J K = moving.A.variety.hom)
    (sections : ∀ j (a : moving.A.variety.left), ∃ V : moving.A.variety.left.Opens, a ∈ V ∧
      ∃ s : openSource B V ⟶ S j, s ≫ f j = openArrow B V)
    (hgA : milneGoodModel moving.A) (hgB : milneGoodModel reference.A)
    (hetA : milneNormalization L moving.A) (hetB : milneNormalization L reference.A)
    (proj : ((fun k => b₁ (mapFieldPoints (u ≫ Pi.π (fun _ : I => B) k)
      (restrictPoints G (fieldPointArrow K L) R)))) =
      fun j => weierstrassBasePoint W L (P j))
    (e : ∀ l : Nat.Primes, killedBy l.val El →+ (killedBy l.val El →+ killedBy l.val (Additive Lˣ)))
    (alt : ∀ l v, e l v v = 0)
    (comparison : ∀ l : Nat.Primes, ∀ (x y : killedBy l.val El),
      x.val = (periodTower W L moving.betti.exp moving.betti.Λ moving.betti.hexp moving.betti.hinj moving.betti.exactness moving.betti.ha).val l 0 0 →
      y.val = (periodTower W L moving.betti.exp moving.betti.Λ moving.betti.hexp moving.betti.hinj moving.betti.exactness moving.betti.ha).val l 0 1 →
      algebraMap L ℂ (((e l x y).val.toMul) : L) =
        Complex.exp (2 * Real.pi * Complex.I * ((-E 0 1 : ℤ) : ℂ) / l.val))
    (weil : ∀ l : Nat.Primes, ∀ (g : (weierstrassKernel W L l.val)) v w, torsionTranslate l.val g (e l v w) =
      e l (torsionTranslate l.val g v) (torsionTranslate l.val g w))
    (D : ∀ l : Nat.Primes, ∀ j : PairIndex I, CurveRigidGeometry l.val (weierstrassBasePoint W L (P j.val.2))
      ⟨moving.tower P l 0 j.val.2, moving.start P l j.val.2⟩
      (weierstrassKernel_base W L l.val (P j.val.2)) (curveTorusInjection L (curve_torus_multiplication K comult) (i j)) (moving.b.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))) (e l))

    (pairings : ∀ (p : Nat.Primes) (n : ℕ), PerfectWeil W L (p.val^n) ∧ PerfectWeil W₀ L (p.val^n))
    (image : (moving.betti.tate.range.FiniteIndex ∧
      ∃ A : ∀ p : Nat.Primes, Mat2 ℚ_[p.val],
        (∀ (p : Nat.Primes) (t : ℚ_[p.val]), A p ≠ t • (1 : Mat2 ℚ_[p.val])) ∧
        ∀ p g, A p * (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (reference.betti.tate g p).val =
          (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (reference.betti.tate g p).val * A p) ∨
      (moving.betti.sameDetTate d₀ (moving.betti.weilDetOfPerfect d₀ pairings)).range.FiniteIndex)
    (H : AddSubgroup (I → El))
    (indep : LinearIndependent ℤ P)
    (multiple : ∃ m : ℕ, 0 < m ∧ m • (fun i => weierstrassBasePoint W L (P i)) ∈ H)
    (maps : AddSubgroup ((I → El) →+ El))
    (rowProj : ∀ i, detectorProjection i ∈ maps)
    (nonCM : ∀ f ∈ maps, ∀ i : I, ∃ n : ℤ, ∀ z : El, f (Pi.single i z) = n • z)
    (complement : H ≠ ⊤ → ∃ (D : AddSubgroup (I → El)) (n : ℕ)
      (u : (I → El) →+ (H × D)), 0 < n ∧
      (∀ (a : H) (b : D), u ((a : I → El) + (b : I → El)) = n • (a,b)) ∧
      ∀ i : I, ((detectorProjection i).comp H.subtype).comp
        ((AddMonoidHom.fst H D).comp u) ∈ maps)
    (relative : letI : TopologicalSpace El := ⊥
                ∃ V : Set (adelicTate I El), IsOpen V ∧
                  ((adelicKummerMap W L P (moving.tower P) (moving.start P) (moving.step P)).range : Set (adelicTate I El)) =
                    V ∩ {x | ∀ l n, x.val l n ∈ H})
    (N : ℕ → ℕ) [∀ t, NeZero (N t)]
    (pool : ℕ → Finset ℕ) [∀ t, ∀ p : ↥(pool t), Fact p.val.Prime]
    (y : ℕ → ℕ) (hy : Tendsto y atTop atTop)
    (lower : ∀ᶠ t in atTop, ∀ p ∈ pool t, y t ≤ p)
    (hd : ∀ t, ∀ p : ↥(pool t), p.val ∣ N t) :
    ∃ M : ℕ → IntermediateField K L, (∀ t, FiniteDimensional K (M t)) ∧
      (∀ t, Normal K (M t)) ∧
      (∀ t, Module.finrank K (M t) ≤ N t ^ (Fintype.card (Col I (PairIndex I)) ^ 2 +
        Fintype.card (Col I (PairIndex I)) + 1 + 7 + 7)) ∧
      (∀ [∀ t, NumberField (M t)] [∀ t, IsGalois K (M t)] [∀ t, FiniteDimensional K (M t)]
        [∀ t, IsScalarTower ℚ K (M t)] (m : ℕ → ℕ) (d : ℕ),
        Tendsto m atTop atTop → (∀ t, N t ≤ m t ^ d) → (∀ t T, fwDifferentBound K (M t) T) →
        let b := Fintype.card (Col I (PairIndex I)) ^ 2 + Fintype.card (Col I (PairIndex I)) + 1 + 7 + 7
        ∃ C : ℝ, ∀ᶠ t in atTop, 0 < m t ∧ C ≤ (m t : ℝ) ∧
          (Module.finrank ℚ (M t) : ℝ) + Q484.Division.rootDiscr (M t) ≤
            C * ((m t ^ d : ℕ) : ℝ) ^ (b + 1) ∧
          Real.logb 2 (Module.finrank ℚ (M t) : ℝ) +
          Real.logb 2 |(NumberField.discr (M t) : ℝ)| / (Module.finrank ℚ (M t) : ℝ) ≤
          ((2 * (d * (b + 1) + 1) : ℕ) : ℝ) * Real.logb 2 (m t : ℝ)) ∧
      (∃ Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))),
        ∀ t, N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R) ∧
      (∀ X : ℕ → ExtPts, (∀ t, N t • X t = restrictPoints G (fieldPointArrow K L) R) →
        ∃ Y : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))),
          (∀ t, N t • Y t = restrictPoints G (fieldPointArrow K (M t)) R) ∧
          (∀ t, towerPoints K (M t) L G (Y t) = X t)) ∧
      ∀ (Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
        (hQ : ∀ t, N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R),
        (∀ t, (M t).fixingSubgroup = divStabilizer K L (N t) (towerPoints K (M t) L G (Q t)) ⊓
          divStabilizer K L (N t) (0 : fieldRows B₀ L) ⊓ divStabilizer K L (N t) (0 : fieldRows B L)) ∧
        CurveBases G B B₀ I k (-E 0 1) R (fun t => ↥(M t)) N Q hQ pool hd
      (let π := fun j => moving.b.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
       let φ := (schemeFibreEquiv (L := L) f u v sq).trans
         (fibreChange b₁ (fun j => mapFieldPoints (L := L) (f j)))
       BettiMatch W W₀ d₀ d₁ G B B₀ (fun t => ↥(M t)) N b₀ b₁
         (realizedInjection π (fun j => curveTorusInjection L (curve_torus_multiplication K comult) (i j)) (fun j => curve_torus_exact (curve_torus_multiplication K comult) (i j) (f j) (zero j) (ex j) b₁) φ) (realizedProjection π φ)) := by
  have mul := curve_torus_multiplication K comult
  obtain ⟨M,hM,nM,bound,⟨Q,hQ⟩,lift,bases⟩ :=
    actual_curve_fields W W₀ reference moving G k n hn E skew unit P R f u v sq hb₀ hb₁
      (fun j => curveTorusInjection L mul (i j))
      (fun j => moving.b.surjective.comp (curve_local_onto (L := L) (f j) (sections j)))
      (fun j => curve_torus_injective mul (i j))
      (fun j => curve_torus_exact mul (i j) (f j) (zero j) (ex j) b₁)
      (curveFieldEquiv_inc (L := L) mul W i) proj e alt comparison weil D pairings image H
      indep multiple maps rowProj nonCM complement relative N pool y hy lower hd
  refine ⟨M,hM,nM,bound,?_,⟨Q,hQ⟩,lift,bases⟩
  intro hNF hGal hFD hTower m d hm hn' fw b
  exact curve_zariski_cost G R moving.A reference.A f u v sq comult i zero ex emb hemb sections
    hgA hgB hetA hetB M N m d b hm hn' bound Q hQ (bases Q hQ).1 fw

end Q484.JointCrystal
