import Q484.Height.WeierstrassPoincare
import Q484.Height.SchemeFibre
import Q484.Height.FibreChange
import Q484.Height.PeriodTower
import Q484.Height.RootTower
import Q484.Height.RigidFrame
import Q484.Height.CofiniteCast
open CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry WeierstrassCurve.Affine
noncomputable section

attribute [local instance] weierstrassKernelAction weierstrassKernelUnits

variable {K L I : Type} [Field K] [Field L] [Algebra K L] [CharZero L] [IsAlgClosed L]
  [DecidableEq K] [DecidableEq L] [LinearOrder I] [Fintype I]
  (W : WeierstrassCurve.Affine K) [W.IsElliptic]
  (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]

attribute [local instance] cartierFact
local notation "El" => Point (W.baseChange L)
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))


/-- The actual division tower and the rigidified pullbacks determine the
Cartier pairing on marked classes, and the lattice comparison fixes
one integral orientation before choosing the auxiliary prime.
For the complement of the zero section of O(D), the coordinate of
a fixed vector is the inverse of the frame, hence the inverse in
the comparison with Milne, §16, Example 16.3. The divisor [O]−[−P]
is the negative of the polarization of O([O]) in Milne §10, so the
second argument in that comparison also changes sign. -/
theorem geometric_poincare_image [Algebra L ℂ]
    (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
    (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
    (exactness : ∀ x, exp x = 0 ↔ ∃ z, Λ z = x)
    (ha : ∀ N : ℕ, N ≠ 0 → Nat.card (killedBy N El) = N ^ 2)
    {B : Over (Spec (.of K))} {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (u : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback u v (fibreBaseArrow I B) (fibreTupleArrow f))
    [GrpObj B] [IsCommMonObj B] [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (b : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ El)
    (hb : ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) y, b (g • y) = g • b y)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (n : ℤ) (nonzero : n ≠ 0)
    (E : Matrix (Fin 2) (Fin 2) ℤ)
    (skew : ∀ i j, E i j = -E j i) (unit : IsUnit E.det)
    (P : I → W.Point) (tower : Nat.Primes → ℕ → I → El)
    (start : ∀ l j, l.val • tower l 0 j = weierstrassBasePoint W L (P j))
    (step : ∀ l k j, l.val • tower l (k+1) j = tower l k j)
    (incMap : ∀ j, Additive Lˣ →+ schemePoints (S j) (Over.mk (fieldSpecMap K L)))
    (onto : ∀ j, Function.Surjective (b.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))))
    (inj : ∀ j, Function.Injective (incMap j))
    (hex : ∀ j y, b (mapFieldPoints (L := L) (f j) y) = 0 ↔ ∃ z, incMap j z = y)
    (inc : ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) j z, incMap j (g • z) = g • incMap j z)
    (proj : ((fun k => b (mapFieldPoints (u ≫ Pi.π (fun _ : I => B) k)
      (restrictPoints G (fieldPointArrow K L) R)))) =
      fun j => weierstrassBasePoint W L (P j))
    (ho : letI : TopologicalSpace El := ⊥
          IsOpen ((adelicKummerMap W L P tower start step).range : Set (adelicTate I El))) :
    ((-E 0 1 = 1 ∨ -E 0 1 = -1) ∧
    ∀ᶠ l : Nat.Primes in Filter.cofinite,
    let period := algebraicPeriod W L exp Λ hexp hinj exactness l.val l.property.ne_zero (ha _ l.property.ne_zero)
    let surj := algebraicPeriod_surjective W L exp Λ hexp hinj exactness l.val l.property.ne_zero (ha _ l.property.ne_zero)
    let ker := algebraicPeriod_ker W L exp Λ hexp hinj exactness l.val l.property.ne_zero (ha _ l.property.ne_zero)
    let π := fun j => b.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
    let φ := (schemeFibreEquiv (L := L) f u v sq).trans
      (fibreChange b (fun j => mapFieldPoints (L := L) (f j)))
    let ζ := canonicalRoot L l.val l.property.ne_zero
    ∀
    (e : killedBy l.val El →+ (killedBy l.val El →+ killedBy l.val (Additive Lˣ)))
    (alt : ∀ v, e v v = 0)
    (comparison : ∀ (x y : killedBy l.val El),
      x.val = (periodTower W L exp Λ hexp hinj exactness ha).val l 0 0 →
      y.val = (periodTower W L exp Λ hexp hinj exactness ha).val l 0 1 →
      algebraMap L ℂ ((e x y).val.toMul : L) =
        Complex.exp (2 * Real.pi * Complex.I * ((-E 0 1 : ℤ) : ℂ) / l.val))
    (weil : ∀ (g : (weierstrassKernel W L l.val)) v w, torsionTranslate l.val g (e v w) =
      e (torsionTranslate l.val g v) (torsionTranslate l.val g w))
    (D : ∀ j : PairIndex I, RigidFrame l.val (weierstrassBasePoint W L (P j.val.2))
      ⟨tower l 0 j.val.2, start l j.val.2⟩
      (weierstrassKernel_base W L l.val (P j.val.2)) (incMap j) (π j) e)
    (div : Function.Surjective (fun a : El => l.val • a)),
    let i := realizedInjection π incMap hex φ
    let p := realizedProjection π φ
    let r := restrictPoints G (fieldPointArrow K L) R
    ∃ (Q : ExtPts) (b : killedBy l.val ExtPts ≃+ TorsionCoords I l.val)
      (hs : l.val • (n • Q) = n • r) (fixed' : ∀ g : (weierstrassKernel W L l.val), g • (n • r) = n • r),
      l.val • Q = r ∧ p Q = tower l 0 ∧
      (∀ y, (b y).1 = coordinateKilledBy l.val I (bettiBasis l.val period surj ker) (torsionProjection l.val p y)) ∧
      (∀ z, b (torsionProjection l.val i z) =
        (0,coordinateKilledBy l.val (PairIndex I) (bettiRoot l.val ζ (canonicalRoot_primitive L l.val l.property.ne_zero)) z)) ∧
      ∀ (v : I → ZMod l.val × ZMod l.val) (c : PairIndex I → ZMod l.val), ∃ g : (weierstrassKernel W L l.val),
        ∀ y, withPureCopies (markedInBasis l.val (n • r) fixed'
          (mOneBasis l.val (n • r) (n • Q) hs b)) g y =
          heisenberg ((-E 0 1 : ℤ) : ZMod l.val) (n : ZMod l.val) v c y) := by
  obtain ⟨hs, h⟩ := weierstrass_poincare_image W G E skew unit P tower start step ho
  refine ⟨hs, ?_⟩
  filter_upwards [h, cofinite_cast n nonzero, cofinite_cast 2 (by decide)] with l hl hn ht
  intro period surj ker π φ ζ e alt comparison weil D div
  have ht2 : (2 : ZMod l.val) ≠ 0 := by simpa using ht
  have hz := canonicalRoot_spec L l.val l.property.ne_zero
  have hζ := canonicalRoot_primitive L l.val l.property.ne_zero
  have orient : (e (period (1,0)) (-(period (0,1)))).val.toMul⁻¹ = ζ ^ (-E 0 1) := by
    rw [map_neg]
    change ((e (period (1,0)) (period (0,1))).val.toMul⁻¹)⁻¹ = _
    rw [inv_inv]
    exact complexRoot_descend_exp l.val ζ hz _ _ (comparison _ _
      (periodTower_fst W L exp Λ hexp hinj exactness ha l).symm
      (periodTower_snd W L exp Λ hexp hinj exactness ha l).symm)
  exact hl period surj ker R ζ hζ n hn ht2 e alt orient weil (fun j => schemePoints (S j) (Over.mk (fieldSpecMap K L))) incMap π onto inj hex (inc l)
    (fibreChange_comm b (fun j => mapFieldPoints (L := L) (f j)) (hb l)
      (fun (σ : weierstrassKernel W L l.val) j x => mapFieldPoints_smul (f j) σ.val x))
    φ (fun g y => (congrArg (fibreChange b (fun j => mapFieldPoints (L := L) (f j)))
       (schemeFibreEquiv_smul f u v sq (weierstrassKernel W L l.val) g y)).trans
         (fibreChange_smul b (fun j => mapFieldPoints (L := L) (f j)) (hb l)
           (fun (σ : weierstrassKernel W L l.val) j x => mapFieldPoints_smul (f j) σ.val x)
           g (schemeFibreEquiv f u v sq y))) proj (fun j => (D j).toRigidPull) div

end
end Q484.Height
