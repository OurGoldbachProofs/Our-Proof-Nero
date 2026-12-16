import Q484.JointCrystal.CurveGeometric
import Q484.JointCrystal.CurveKummer
import Q484.Height.GeometricPoincare
import Q484.Height.MarkedTower
import Q484.Height.EllipticLift

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction

variable {I K M L : Type} [LinearOrder I] [Fintype I]
  [Field K] [Field M] [Field L] [Algebra K L] [Algebra K M] [Algebra M L]
  [IsScalarTower K M L] [Normal K M] [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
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
local notation "FinPts" => schemePoints G (Over.mk (fieldSpecMap K M))

theorem curve_galois_column_image (N : ℕ) [NeZero N] (k : ℕ)
    (n : ℤ) (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (Q : FinPts) (hQ : N • Q = restrictPoints G (fieldPointArrow K M) R)
    (onto : Function.Surjective (torsionProjection N (towerPoints K M L G)))
    (β₀ : killedBy N (schemePoints B₀ (Over.mk (fieldSpecMap K M))) ≃+ ZMod N × ZMod N)
    (β : killedBy N (schemePoints B (Over.mk (fieldSpecMap K M))) ≃+ ZMod N × ZMod N)
    (i : (PairIndex I → Additive Lˣ) →+ ExtPts) (π : ExtPts →+ (I → El))
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hex : ∀ y, π y = 0 ↔ ∃ z, i z = y)
    (div : ∀ m : ℕ, 0 < m → Function.Surjective (fun a : El => m • a))
    (b₂ : schemePoints B₀ (Over.mk (fieldSpecMap K L)) ≃+ Point (W₀.baseChange L))
    (hb₂ : ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W₀ L l.val) y, b₂ (g • y) = g • b₂ y)
    (b₀ : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ El)
    (hb₀ : ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) y, b₀ (g • y) = g • b₀ y) :
    let P := restrictPoints G (fieldPointArrow K M) R
    let r := restrictPoints G (fieldPointArrow K L) R
    ∃ (b : killedBy N FinPts ≃+ TorsionCoords I N),
    (∀ z, (b z).1 = coordinateKilledBy N I (BaseCoord N (NeZero.ne N) (ha _ (NeZero.ne N)))
      (torsionProjection N π (torsionProjection N (towerPoints K M L G) z))) ∧
    (∀ z w, torsionProjection N (towerPoints K M L G) z = torsionProjection N i w →
      (b z).2 = coordinateKilledBy N (PairIndex I) (canonicalBettiRoot L N (NeZero.ne N)) w) ∧
    ∀ (p : ℕ) [Fact p.Prime] (h : p ∣ N) (hn : (n : ZMod p) ≠ 0)
      (base : ∀ g : curveKernelPair W W₀ L p, g • (n • r) = n • r)
      (e : ZMod p) (q₀ : ExtPts) (hq₀ : p • q₀ = n • r)
      (d : killedBy p ExtPts ≃+ TorsionCoords I p)
      (hd : ∀ z, (d z).1 = coordinateKilledBy p I (BaseCoord p (NeZero.ne p) (ha _ (NeZero.ne p)))
        (torsionProjection p π z))
      (ht : ∀ w, d (torsionProjection p i w) = (0,coordinateKilledBy p (PairIndex I)
        (bettiRoot p (canonicalRoot L p (NeZero.ne p)) (canonicalRoot_primitive L p (NeZero.ne p))) w))
      (full : ∀ u c, ∃ gaux : curveKernelPair W W₀ L p, ∀ z, withPureCopies
        (markedInBasis p (n • r) base (mOneBasis p (n • r) q₀ hq₀ d)) gaux z = heisenberg e (n : ZMod p) u c z)
      (u : I → ZMod p × ZMod p) (c : PairIndex I → ZMod p),
    ∃ g : M ≃ₐ[K] M, ∀ x, reduceRepresentation h (wordRepresentation k
      (columnProduct (columnLinear N P Q hQ (fun g : M ≃ₐ[K] M => smul_extendPoints g R) b)
        (doublePure N β₀ β))) g x =
      (Matrix.of fun a a' : MarkWord I (PairIndex I) k =>
        ∏ t, markFieldMatrix (fun j : PairIndex I => j.val.1) (fun j => j.val.2)
          e (n : ZMod p) u c (a t) (a' t)).mulVec x := by
  intro P r
  let j₀ := b₀.toAddMonoidHom.comp (towerPoints K M L B)
  have hj₀ : Function.Injective j₀ := b₀.injective.comp (towerPoints_injective K M L B)
  let j₂ := b₂.toAddMonoidHom.comp (towerPoints K M L B₀)
  have hj₂ : Function.Injective j₂ := b₂.injective.comp (towerPoints_injective K M L B₀)
  have hr : towerPoints K M L G P = r := by
    have h : towerArrow K M L ≫ fieldPointArrow K M = fieldPointArrow K L := by
      apply Over.OverMorphism.ext
      exact Over.w (towerArrow K M L)
    change Additive.ofMul (towerArrow K M L ≫ fieldPointArrow K M ≫ R.toMul) =
      Additive.ofMul (fieldPointArrow K L ≫ R.toMul)
    rw [← Category.assoc,h]
  obtain ⟨b,ab,tor,hb⟩ := curve_geometric_column_image W exp Λ hexp hinj exactness ha N k β₀ β n
    (towerPoints K M L G) P (n • r) (by rw [map_zsmul,hr])
    (fun g : M ≃ₐ[K] M => smul_extendPoints g R) Q hQ (towerPoints_injective K M L G)
    onto i π hi hπ hex (splitTorus_divisible N (NeZero.pos N)) W₀ j₂ hj₂ j₀ hj₀
  refine ⟨b,ab,tor,?_⟩
  intro p inst h hn base e q₀ hq₀ d hd ht full u c
  have hm := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) h) (NeZero.pos p)
  have da : Function.Surjective (fun a : ExtPts => (N/p) • a) := by
    intro y
    choose x hx using fun t => div (N/p) hm (π y t)
    obtain ⟨z,hz,_⟩ := lift_division_point (N/p) i π hπ hex
      (splitTorus_divisible (N/p) hm) y x (funext hx)
    exact ⟨z,hz⟩
  letI : DistribMulAction (curveKernelPair W W₀ L p) (Point (W.baseChange L)) :=
    letI := weierstrassAction W L
    { smul := fun g y => g.val • y
      one_smul := fun y => one_smul (L ≃ₐ[K] L) y
      mul_smul := fun g h y => mul_smul g.val h.val y
      smul_zero := fun g => smul_zero g.val
      smul_add := fun g y z => smul_add g.val y z }
  letI : DistribMulAction (curveKernelPair W W₀ L p) (Point (W₀.baseChange L)) :=
    letI := weierstrassAction W₀ L
    { smul := fun g y => g.val • y
      one_smul := fun y => one_smul (L ≃ₐ[K] L) y
      mul_smul := fun g h y => mul_smul g.val h.val y
      smul_zero := fun g => smul_zero g.val
      smul_add := fun g y z => smul_add g.val y z }
  exact hb p h hn (curveKernelPair W W₀ L p) base (fun g => g.val.restrictNormal M)
    (fun g => towerPoints_commutes K M L G g.val)
    (fun g y => (congrArg b₂ (towerPoints_commutes K M L B₀ g.val y)).trans
      (hb₂ ⟨p,inst.out⟩ ⟨g.val,g.property.2⟩ _))
    (fun g z hz => g.property.2 ⟨z,hz⟩)
    (fun g y => (congrArg b₀ (towerPoints_commutes K M L B g.val y)).trans
      (hb₀ ⟨p,inst.out⟩ ⟨g.val,g.property.1⟩ _))
    (fun g z hz => g.property.1 ⟨z,hz⟩) da e q₀ hq₀ d hd ht full u c

end Q484.JointCrystal


